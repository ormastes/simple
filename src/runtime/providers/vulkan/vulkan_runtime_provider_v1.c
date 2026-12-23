#ifndef _WIN32
#define _POSIX_C_SOURCE 200809L
#endif

#include "vulkan_runtime_provider_v1.h"

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <dlfcn.h>
#include <pthread.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#endif

#include <limits.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * Zero-SDK Vulkan ABI definitions (64-bit / C11)
 * ============================================================================ */

typedef uint32_t VkFlags;
typedef uint32_t VkBool32;
typedef uint64_t VkDeviceSize;
typedef int32_t VkResult;

typedef struct VkInstance_T *VkInstance;
typedef struct VkPhysicalDevice_T *VkPhysicalDevice;
typedef struct VkDevice_T *VkDevice;
typedef struct VkQueue_T *VkQueue;
typedef struct VkCommandBuffer_T *VkCommandBuffer;

typedef uint64_t VkDeviceMemory;
typedef uint64_t VkBuffer;
typedef uint64_t VkShaderModule;
typedef uint64_t VkDescriptorSetLayout;
typedef uint64_t VkPipelineLayout;
typedef uint64_t VkPipeline;
typedef uint64_t VkPipelineCache;
typedef uint64_t VkDescriptorPool;
typedef uint64_t VkDescriptorSet;
typedef uint64_t VkCommandPool;
typedef uint64_t VkFence;
typedef uint64_t VkSemaphore;
typedef uint64_t VkQueryPool;
typedef uint64_t VkImage;

#define VK_SUCCESS 0
#define VK_NOT_READY 1
#define VK_TIMEOUT 2
#define VK_TRUE 1u
#define VK_FALSE 0u
#define VK_NULL_HANDLE 0ULL
#define VK_WHOLE_SIZE (~0ULL)
#define VK_QUEUE_FAMILY_IGNORED (~0U)

#define VK_MAKE_VERSION(major, minor, patch) \
    ((((uint32_t)(major)) << 22) | (((uint32_t)(minor)) << 12) | ((uint32_t)(patch)))
#define VK_API_VERSION_1_0 VK_MAKE_VERSION(1, 0, 0)
#define VK_API_VERSION_1_1 VK_MAKE_VERSION(1, 1, 0)
#define VK_API_VERSION_1_2 VK_MAKE_VERSION(1, 2, 0)
#define VK_API_VERSION_1_3 VK_MAKE_VERSION(1, 3, 0)

enum {
    VK_STRUCTURE_TYPE_APPLICATION_INFO = 0,
    VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO = 1,
    VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO = 2,
    VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO = 3,
    VK_STRUCTURE_TYPE_SUBMIT_INFO = 4,
    VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO = 5,
    VK_STRUCTURE_TYPE_FENCE_CREATE_INFO = 8,
    VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO = 9,
    VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO = 11,
    VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO = 12,
    VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO = 16,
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
    VK_STRUCTURE_TYPE_MEMORY_BARRIER = 46,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2 = 1000059000,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2 = 1000059001,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_ID_PROPERTIES = 1000071004,
    VK_STRUCTURE_TYPE_EXTERNAL_MEMORY_BUFFER_CREATE_INFO = 1000072000,
    VK_STRUCTURE_TYPE_EXPORT_MEMORY_ALLOCATE_INFO = 1000072002,
    VK_STRUCTURE_TYPE_MEMORY_GET_FD_INFO_KHR = 1000074002,
    VK_STRUCTURE_TYPE_EXPORT_SEMAPHORE_CREATE_INFO = 1000077000,
    VK_STRUCTURE_TYPE_SEMAPHORE_GET_FD_INFO_KHR = 1000079001,
    VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO = 1000127001,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MAINTENANCE_3_PROPERTIES = 1000168000,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES = 1000196000,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FLOAT_CONTROLS_PROPERTIES = 1000197000,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MAINTENANCE_4_FEATURES = 1000413000,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MAINTENANCE_4_PROPERTIES = 1000413001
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

#define VK_BUFFER_USAGE_TRANSFER_SRC_BIT 0x00000001u
#define VK_BUFFER_USAGE_TRANSFER_DST_BIT 0x00000002u
#define VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT 0x00000010u
#define VK_BUFFER_USAGE_STORAGE_BUFFER_BIT 0x00000020u
#define VK_BUFFER_USAGE_INDEX_BUFFER_BIT 0x00000040u
#define VK_BUFFER_USAGE_VERTEX_BUFFER_BIT 0x00000080u

#define VK_SHARING_MODE_EXCLUSIVE 0
#define VK_SHADER_STAGE_COMPUTE_BIT 0x00000020u
#define VK_DESCRIPTOR_TYPE_STORAGE_BUFFER 7
#define VK_DESCRIPTOR_POOL_CREATE_FREE_DESCRIPTOR_SET_BIT 0x00000001u
#define VK_PIPELINE_BIND_POINT_COMPUTE 1
#define VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT 0x00000002u
#define VK_COMMAND_BUFFER_LEVEL_PRIMARY 0
#define VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT 0x00000001u
#define VK_FENCE_CREATE_SIGNALED_BIT 0x00000001u

#define VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT 0x00000001u
#define VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT 0x00000800u
#define VK_PIPELINE_STAGE_TRANSFER_BIT 0x00001000u
#define VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT 0x00002000u
#define VK_PIPELINE_STAGE_HOST_BIT 0x00004000u
#define VK_PIPELINE_STAGE_ALL_COMMANDS_BIT 0x00010000u
#define VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD_BIT 0x00000001u
#define VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD_BIT 0x00000001u
#define VK_QUERY_TYPE_TIMESTAMP 2u
#define VK_QUERY_RESULT_64_BIT 0x00000001u
#define VK_QUERY_RESULT_WAIT_BIT 0x00000002u
#define VK_ACCESS_SHADER_READ_BIT 0x00000020u
#define VK_ACCESS_SHADER_WRITE_BIT 0x00000040u
#define VK_ACCESS_TRANSFER_READ_BIT 0x00000800u
#define VK_ACCESS_TRANSFER_WRITE_BIT 0x00001000u
#define VK_ACCESS_HOST_READ_BIT 0x00002000u

typedef struct VkApplicationInfo {
    uint32_t sType;
    const void *pNext;
    const char *pApplicationName;
    uint32_t applicationVersion;
    const char *pEngineName;
    uint32_t engineVersion;
    uint32_t apiVersion;
} VkApplicationInfo;

typedef struct VkInstanceCreateInfo {
    uint32_t sType;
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
    char deviceName[256];
    uint8_t pipelineCacheUUID[16];
    VkPhysicalDeviceLimits limits;
    VkPhysicalDeviceSparseProperties sparseProperties;
} VkPhysicalDeviceProperties;

typedef struct VkPhysicalDeviceProperties2 {
    uint32_t sType;
    void *pNext;
    VkPhysicalDeviceProperties properties;
} VkPhysicalDeviceProperties2;

typedef struct VkPhysicalDeviceIDProperties {
    uint32_t sType;
    void *pNext;
    uint8_t deviceUUID[16];
    uint8_t driverUUID[16];
    uint8_t deviceLUID[8];
    uint32_t deviceNodeMask;
    VkBool32 deviceLUIDValid;
} VkPhysicalDeviceIDProperties;

typedef struct VkPhysicalDeviceMaintenance3Properties {
    uint32_t sType;
    void *pNext;
    uint32_t maxPerSetDescriptors;
    VkDeviceSize maxMemoryAllocationSize;
} VkPhysicalDeviceMaintenance3Properties;

typedef struct VkPhysicalDeviceMaintenance4Features {
    uint32_t sType;
    void *pNext;
    VkBool32 maintenance4;
} VkPhysicalDeviceMaintenance4Features;

typedef struct VkPhysicalDeviceMaintenance4Properties {
    uint32_t sType;
    void *pNext;
    VkDeviceSize maxBufferSize;
} VkPhysicalDeviceMaintenance4Properties;

typedef struct VkPhysicalDeviceFeatures2 {
    uint32_t sType;
    void *pNext;
    uint32_t features[55]; /* VkPhysicalDeviceFeatures has 55 VkBool32 fields */
} VkPhysicalDeviceFeatures2;

typedef struct VkPhysicalDeviceFloatControlsProperties {
    uint32_t sType;
    void *pNext;
    uint32_t denormBehaviorIndependence;
    uint32_t roundingModeIndependence;
    VkBool32 shaderSignedZeroInfNanPreserveFloat16;
    VkBool32 shaderSignedZeroInfNanPreserveFloat32;
    VkBool32 shaderSignedZeroInfNanPreserveFloat64;
    VkBool32 shaderDenormPreserveFloat16;
    VkBool32 shaderDenormPreserveFloat32;
    VkBool32 shaderDenormPreserveFloat64;
    VkBool32 shaderDenormFlushToZeroFloat16;
    VkBool32 shaderDenormFlushToZeroFloat32;
    VkBool32 shaderDenormFlushToZeroFloat64;
    VkBool32 shaderRoundingModeRTEFloat16;
    VkBool32 shaderRoundingModeRTEFloat32;
    VkBool32 shaderRoundingModeRTEFloat64;
    VkBool32 shaderRoundingModeRTZFloat16;
    VkBool32 shaderRoundingModeRTZFloat32;
    VkBool32 shaderRoundingModeRTZFloat64;
} VkPhysicalDeviceFloatControlsProperties;

typedef struct VkExtensionProperties {
    char extensionName[256];
    uint32_t specVersion;
} VkExtensionProperties;

typedef struct VkExtent3D {
    uint32_t width;
    uint32_t height;
    uint32_t depth;
} VkExtent3D;

typedef struct VkQueueFamilyProperties {
    VkFlags queueFlags;
    uint32_t queueCount;
    uint32_t timestampValidBits;
    VkExtent3D minImageTransferGranularity;
} VkQueueFamilyProperties;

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
    VkMemoryType memoryTypes[32];
    uint32_t memoryHeapCount;
    VkMemoryHeap memoryHeaps[16];
} VkPhysicalDeviceMemoryProperties;

typedef struct VkDeviceQueueCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    uint32_t queueFamilyIndex;
    uint32_t queueCount;
    const float *pQueuePriorities;
} VkDeviceQueueCreateInfo;

typedef struct VkDeviceCreateInfo {
    uint32_t sType;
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
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    VkDeviceSize size;
    VkFlags usage;
    uint32_t sharingMode;
    uint32_t queueFamilyIndexCount;
    const uint32_t *pQueueFamilyIndices;
} VkBufferCreateInfo;

typedef struct VkMemoryRequirements {
    VkDeviceSize size;
    VkDeviceSize alignment;
    uint32_t memoryTypeBits;
} VkMemoryRequirements;

typedef struct VkMemoryAllocateInfo {
    uint32_t sType;
    const void *pNext;
    VkDeviceSize allocationSize;
    uint32_t memoryTypeIndex;
} VkMemoryAllocateInfo;

typedef struct VkShaderModuleCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    size_t codeSize;
    const uint32_t *pCode;
} VkShaderModuleCreateInfo;

typedef struct VkDescriptorSetLayoutBinding {
    uint32_t binding;
    uint32_t descriptorType;
    uint32_t descriptorCount;
    VkFlags stageFlags;
    const void *pImmutableSamplers;
} VkDescriptorSetLayoutBinding;

typedef struct VkDescriptorSetLayoutCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    uint32_t bindingCount;
    const VkDescriptorSetLayoutBinding *pBindings;
} VkDescriptorSetLayoutCreateInfo;

typedef struct VkPushConstantRange {
    VkFlags stageFlags;
    uint32_t offset;
    uint32_t size;
} VkPushConstantRange;

typedef struct VkPipelineLayoutCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    uint32_t setLayoutCount;
    const VkDescriptorSetLayout *pSetLayouts;
    uint32_t pushConstantRangeCount;
    const VkPushConstantRange *pPushConstantRanges;
} VkPipelineLayoutCreateInfo;

typedef struct VkPipelineShaderStageCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    VkFlags stage;
    VkShaderModule module;
    const char *pName;
    const void *pSpecializationInfo;
} VkPipelineShaderStageCreateInfo;

typedef struct VkComputePipelineCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    VkPipelineShaderStageCreateInfo stage;
    VkPipelineLayout layout;
    VkPipeline basePipelineHandle;
    int32_t basePipelineIndex;
} VkComputePipelineCreateInfo;

typedef struct VkDescriptorPoolSize {
    uint32_t type;
    uint32_t descriptorCount;
} VkDescriptorPoolSize;

typedef struct VkDescriptorPoolCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    uint32_t maxSets;
    uint32_t poolSizeCount;
    const VkDescriptorPoolSize *pPoolSizes;
} VkDescriptorPoolCreateInfo;

typedef struct VkDescriptorSetAllocateInfo {
    uint32_t sType;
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
    uint32_t sType;
    const void *pNext;
    VkDescriptorSet dstSet;
    uint32_t dstBinding;
    uint32_t dstArrayElement;
    uint32_t descriptorCount;
    uint32_t descriptorType;
    const void *pImageInfo;
    const VkDescriptorBufferInfo *pBufferInfo;
    const void *pTexelBufferView;
} VkWriteDescriptorSet;

typedef struct VkCommandPoolCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    uint32_t queueFamilyIndex;
} VkCommandPoolCreateInfo;

typedef struct VkCommandBufferAllocateInfo {
    uint32_t sType;
    const void *pNext;
    VkCommandPool commandPool;
    uint32_t level;
    uint32_t commandBufferCount;
} VkCommandBufferAllocateInfo;

typedef struct VkCommandBufferBeginInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    const void *pInheritanceInfo;
} VkCommandBufferBeginInfo;

typedef struct VkMemoryBarrier {
    uint32_t sType;
    const void *pNext;
    VkFlags srcAccessMask;
    VkFlags dstAccessMask;
} VkMemoryBarrier;

typedef struct VkBufferCopy {
    VkDeviceSize srcOffset;
    VkDeviceSize dstOffset;
    VkDeviceSize size;
} VkBufferCopy;

typedef struct VkSubmitInfo {
    uint32_t sType;
    const void *pNext;
    uint32_t waitSemaphoreCount;
    const VkSemaphore *pWaitSemaphores;
    const VkFlags *pWaitDstStageMask;
    uint32_t commandBufferCount;
    const VkCommandBuffer *pCommandBuffers;
    uint32_t signalSemaphoreCount;
    const VkSemaphore *pSignalSemaphores;
} VkSubmitInfo;

typedef struct VkFenceCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
} VkFenceCreateInfo;

typedef struct VkSemaphoreCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
} VkSemaphoreCreateInfo;

typedef struct VkExternalMemoryBufferCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags handleTypes;
} VkExternalMemoryBufferCreateInfo;

typedef struct VkExportMemoryAllocateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags handleTypes;
} VkExportMemoryAllocateInfo;

typedef struct VkMemoryDedicatedAllocateInfo {
    uint32_t sType;
    const void *pNext;
    VkImage image;
    VkBuffer buffer;
} VkMemoryDedicatedAllocateInfo;

typedef struct VkExportSemaphoreCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags handleTypes;
} VkExportSemaphoreCreateInfo;

typedef struct VkMemoryGetFdInfoKHR {
    uint32_t sType;
    const void *pNext;
    VkDeviceMemory memory;
    VkFlags handleType;
} VkMemoryGetFdInfoKHR;

typedef struct VkSemaphoreGetFdInfoKHR {
    uint32_t sType;
    const void *pNext;
    VkSemaphore semaphore;
    VkFlags handleType;
} VkSemaphoreGetFdInfoKHR;

typedef struct VkQueryPoolCreateInfo {
    uint32_t sType;
    const void *pNext;
    VkFlags flags;
    uint32_t queryType;
    uint32_t queryCount;
    VkFlags pipelineStatistics;
} VkQueryPoolCreateInfo;

/* Vulkan calling convention */
#ifdef _WIN32
#define VKAPI_CALL __stdcall
#else
#define VKAPI_CALL
#endif

typedef void (VKAPI_CALL *PFN_vkVoidFunction)(void);
typedef PFN_vkVoidFunction (VKAPI_CALL *PFN_vkGetInstanceProcAddr)(VkInstance, const char *);
typedef PFN_vkVoidFunction (VKAPI_CALL *PFN_vkGetDeviceProcAddr)(VkDevice, const char *);
typedef VkResult (VKAPI_CALL *PFN_vkEnumerateInstanceVersion)(uint32_t *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateInstance)(const VkInstanceCreateInfo *, const void *, VkInstance *);
typedef void (VKAPI_CALL *PFN_vkDestroyInstance)(VkInstance, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkEnumeratePhysicalDevices)(VkInstance, uint32_t *, VkPhysicalDevice *);
typedef void (VKAPI_CALL *PFN_vkGetPhysicalDeviceProperties)(VkPhysicalDevice, VkPhysicalDeviceProperties *);
typedef void (VKAPI_CALL *PFN_vkGetPhysicalDeviceProperties2)(VkPhysicalDevice, VkPhysicalDeviceProperties2 *);
typedef void (VKAPI_CALL *PFN_vkGetPhysicalDeviceFeatures2)(VkPhysicalDevice, VkPhysicalDeviceFeatures2 *);
typedef void (VKAPI_CALL *PFN_vkGetPhysicalDeviceQueueFamilyProperties)(VkPhysicalDevice, uint32_t *, VkQueueFamilyProperties *);
typedef void (VKAPI_CALL *PFN_vkGetPhysicalDeviceMemoryProperties)(VkPhysicalDevice, VkPhysicalDeviceMemoryProperties *);
typedef VkResult (VKAPI_CALL *PFN_vkEnumerateDeviceExtensionProperties)(VkPhysicalDevice, const char *, uint32_t *, VkExtensionProperties *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateDevice)(VkPhysicalDevice, const VkDeviceCreateInfo *, const void *, VkDevice *);
typedef void (VKAPI_CALL *PFN_vkDestroyDevice)(VkDevice, const void *);
typedef void (VKAPI_CALL *PFN_vkGetDeviceQueue)(VkDevice, uint32_t, uint32_t, VkQueue *);
typedef VkResult (VKAPI_CALL *PFN_vkDeviceWaitIdle)(VkDevice);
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
typedef VkResult (VKAPI_CALL *PFN_vkCreateDescriptorSetLayout)(VkDevice, const VkDescriptorSetLayoutCreateInfo *, const void *, VkDescriptorSetLayout *);
typedef void (VKAPI_CALL *PFN_vkDestroyDescriptorSetLayout)(VkDevice, VkDescriptorSetLayout, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkCreatePipelineLayout)(VkDevice, const VkPipelineLayoutCreateInfo *, const void *, VkPipelineLayout *);
typedef void (VKAPI_CALL *PFN_vkDestroyPipelineLayout)(VkDevice, VkPipelineLayout, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateComputePipelines)(VkDevice, VkPipelineCache, uint32_t, const VkComputePipelineCreateInfo *, const void *, VkPipeline *);
typedef void (VKAPI_CALL *PFN_vkDestroyPipeline)(VkDevice, VkPipeline, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateDescriptorPool)(VkDevice, const VkDescriptorPoolCreateInfo *, const void *, VkDescriptorPool *);
typedef void (VKAPI_CALL *PFN_vkDestroyDescriptorPool)(VkDevice, VkDescriptorPool, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkAllocateDescriptorSets)(VkDevice, const VkDescriptorSetAllocateInfo *, VkDescriptorSet *);
typedef void (VKAPI_CALL *PFN_vkUpdateDescriptorSets)(VkDevice, uint32_t, const VkWriteDescriptorSet *, uint32_t, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateCommandPool)(VkDevice, const VkCommandPoolCreateInfo *, const void *, VkCommandPool *);
typedef void (VKAPI_CALL *PFN_vkDestroyCommandPool)(VkDevice, VkCommandPool, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkAllocateCommandBuffers)(VkDevice, const VkCommandBufferAllocateInfo *, VkCommandBuffer *);
typedef void (VKAPI_CALL *PFN_vkFreeCommandBuffers)(VkDevice, VkCommandPool, uint32_t, const VkCommandBuffer *);
typedef VkResult (VKAPI_CALL *PFN_vkBeginCommandBuffer)(VkCommandBuffer, const VkCommandBufferBeginInfo *);
typedef VkResult (VKAPI_CALL *PFN_vkEndCommandBuffer)(VkCommandBuffer);
typedef void (VKAPI_CALL *PFN_vkCmdBindPipeline)(VkCommandBuffer, uint32_t, VkPipeline);
typedef void (VKAPI_CALL *PFN_vkCmdBindDescriptorSets)(VkCommandBuffer, uint32_t, VkPipelineLayout, uint32_t, uint32_t, const VkDescriptorSet *, uint32_t, const uint32_t *);
typedef void (VKAPI_CALL *PFN_vkCmdPushConstants)(VkCommandBuffer, VkPipelineLayout, VkFlags, uint32_t, uint32_t, const void *);
typedef void (VKAPI_CALL *PFN_vkCmdDispatch)(VkCommandBuffer, uint32_t, uint32_t, uint32_t);
typedef void (VKAPI_CALL *PFN_vkCmdPipelineBarrier)(VkCommandBuffer, VkFlags, VkFlags, VkFlags, uint32_t, const VkMemoryBarrier *, uint32_t, const void *, uint32_t, const void *);
typedef void (VKAPI_CALL *PFN_vkCmdCopyBuffer)(VkCommandBuffer, VkBuffer, VkBuffer, uint32_t, const VkBufferCopy *);
typedef VkResult (VKAPI_CALL *PFN_vkQueueSubmit)(VkQueue, uint32_t, const VkSubmitInfo *, VkFence);
typedef VkResult (VKAPI_CALL *PFN_vkCreateFence)(VkDevice, const VkFenceCreateInfo *, const void *, VkFence *);
typedef void (VKAPI_CALL *PFN_vkDestroyFence)(VkDevice, VkFence, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkWaitForFences)(VkDevice, uint32_t, const VkFence *, VkBool32, uint64_t);
typedef VkResult (VKAPI_CALL *PFN_vkResetFences)(VkDevice, uint32_t, const VkFence *);
typedef VkResult (VKAPI_CALL *PFN_vkGetFenceStatus)(VkDevice, VkFence);
typedef VkResult (VKAPI_CALL *PFN_vkCreateQueryPool)(VkDevice, const VkQueryPoolCreateInfo *, const void *, VkQueryPool *);
typedef void (VKAPI_CALL *PFN_vkDestroyQueryPool)(VkDevice, VkQueryPool, const void *);
typedef void (VKAPI_CALL *PFN_vkCmdResetQueryPool)(VkCommandBuffer, VkQueryPool, uint32_t, uint32_t);
typedef void (VKAPI_CALL *PFN_vkCmdWriteTimestamp)(VkCommandBuffer, VkFlags, VkQueryPool, uint32_t);
typedef VkResult (VKAPI_CALL *PFN_vkGetQueryPoolResults)(VkDevice, VkQueryPool, uint32_t, uint32_t, size_t, void *, VkDeviceSize, VkFlags);
typedef VkResult (VKAPI_CALL *PFN_vkCreateSemaphore)(VkDevice, const VkSemaphoreCreateInfo *, const void *, VkSemaphore *);
typedef void (VKAPI_CALL *PFN_vkDestroySemaphore)(VkDevice, VkSemaphore, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkGetMemoryFdKHR)(VkDevice, const VkMemoryGetFdInfoKHR *, int *);
typedef VkResult (VKAPI_CALL *PFN_vkGetSemaphoreFdKHR)(VkDevice, const VkSemaphoreGetFdInfoKHR *, int *);

/* ============================================================================
 * Platform loader + synchronization primitives (zero ctors, zero TLS)
 * ============================================================================ */

#ifdef _WIN32
static void *vk_dl_open(const char *path) {
    return (void *)LoadLibraryExA(path, NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
}
static void *vk_dl_sym(void *lib, const char *name) {
    return (void *)(uintptr_t)GetProcAddress((HMODULE)lib, name);
}
static void vk_dl_close(void *lib) {
    if (lib) FreeLibrary((HMODULE)lib);
}

static CRITICAL_SECTION g_state_cs;
static CRITICAL_SECTION g_quarantine_cs;
static CRITICAL_SECTION g_async_op_cs;
static CRITICAL_SECTION g_async_cs;
static INIT_ONCE g_cs_once = INIT_ONCE_STATIC_INIT;

static BOOL CALLBACK init_all_cs(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once; (void)param; (void)ctx;
    InitializeCriticalSection(&g_state_cs);
    InitializeCriticalSection(&g_quarantine_cs);
    InitializeCriticalSection(&g_async_op_cs);
    InitializeCriticalSection(&g_async_cs);
    return TRUE;
}
static void ensure_locks(void) { InitOnceExecuteOnce(&g_cs_once, init_all_cs, NULL, NULL); }
static void lock_state(void) { ensure_locks(); EnterCriticalSection(&g_state_cs); }
static void unlock_state(void) { LeaveCriticalSection(&g_state_cs); }
static void lock_quarantine(void) { ensure_locks(); EnterCriticalSection(&g_quarantine_cs); }
static void unlock_quarantine(void) { LeaveCriticalSection(&g_quarantine_cs); }
static void lock_async_op(void) { ensure_locks(); EnterCriticalSection(&g_async_op_cs); }
static void unlock_async_op(void) { LeaveCriticalSection(&g_async_op_cs); }
static void lock_async(void) { ensure_locks(); EnterCriticalSection(&g_async_cs); }
static void unlock_async(void) { LeaveCriticalSection(&g_async_cs); }

static int64_t monotonic_now_ns(void) {
    static LARGE_INTEGER freq;
    static int have_freq = 0;
    LARGE_INTEGER ctr;
    if (!have_freq) {
        QueryPerformanceFrequency(&freq);
        have_freq = 1;
    }
    QueryPerformanceCounter(&ctr);
    if (freq.QuadPart <= 0) return 0;
    uint64_t q = (uint64_t)ctr.QuadPart;
    uint64_t f = (uint64_t)freq.QuadPart;
    uint64_t sec = q / f;
    uint64_t rem = q % f;
    uint64_t ns = sec * UINT64_C(1000000000) + (rem * UINT64_C(1000000000)) / f;
    return ns > (uint64_t)INT64_MAX ? INT64_MAX : (int64_t)ns;
}
#else
static void *vk_dl_open(const char *path) { return dlopen(path, RTLD_NOW | RTLD_LOCAL); }
static void *vk_dl_sym(void *lib, const char *name) { return dlsym(lib, name); }
static void vk_dl_close(void *lib) { if (lib) dlclose(lib); }

static pthread_mutex_t g_state_mtx = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t g_quarantine_mtx = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t g_async_op_mtx = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t g_async_mtx = PTHREAD_MUTEX_INITIALIZER;

static void lock_state(void) { pthread_mutex_lock(&g_state_mtx); }
static void unlock_state(void) { pthread_mutex_unlock(&g_state_mtx); }
static void lock_quarantine(void) { pthread_mutex_lock(&g_quarantine_mtx); }
static void unlock_quarantine(void) { pthread_mutex_unlock(&g_quarantine_mtx); }
static void lock_async_op(void) { pthread_mutex_lock(&g_async_op_mtx); }
static void unlock_async_op(void) { pthread_mutex_unlock(&g_async_op_mtx); }
static void lock_async(void) { pthread_mutex_lock(&g_async_mtx); }
static void unlock_async(void) { pthread_mutex_unlock(&g_async_mtx); }

static int64_t monotonic_now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    uint64_t ns = (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
    return ns > (uint64_t)INT64_MAX ? INT64_MAX : (int64_t)ns;
}
#endif

/* ============================================================================
 * Constants & Internal State Structures
 * ============================================================================ */

enum {
    SIMPLE_GPU_PROVIDER_ABI_V1 = 1,
    SIMPLE_GPU_BACKEND_VULKAN = 2,
    MAX_RAW_TRANSFER_BYTES = 2147483647LL, /* ~2 GiB - 1 */
    MAX_PHYSICAL_DEVICES = 16,
    MAX_SHADER_BINDINGS = 32,
    MAX_BUFFERS = 4096,
    MAX_SHADERS = 512,
    MAX_PIPELINES = 512,
    MAX_DESC_SETS = 4096,
    MAX_COMMANDS = 1024,
    MAX_FENCES = 1024,
    MAX_SEMAPHORES = 1024,
    MAX_QUARANTINED = 1024,
    MAX_RETIRED_FENCES = 1024,
    MAX_QUERY_POOLS = 128
};

enum {
    ASYNC_RETIRED = 1,
    ASYNC_PENDING = 0,
    ASYNC_INVALID = -1,
    ASYNC_UNKNOWN = -2,
    ASYNC_WOULD_BLOCK = -3,
    ASYNC_CLOSED = -4,
    ASYNC_QUARANTINED = 2,
    TELEMETRY_WORDS = 64,
    ASYNC_MAX_CAPACITY = 16
};

typedef struct VkLoaderApi {
    void *lib;
    PFN_vkGetInstanceProcAddr get_instance_proc_addr;
    PFN_vkEnumerateInstanceVersion enumerate_instance_version;
    PFN_vkCreateInstance create_instance;
    PFN_vkDestroyInstance destroy_instance;
    PFN_vkEnumeratePhysicalDevices enumerate_physical_devices;
    PFN_vkGetPhysicalDeviceProperties get_physical_device_properties;
    PFN_vkGetPhysicalDeviceProperties2 get_physical_device_properties2;
    PFN_vkGetPhysicalDeviceFeatures2 get_physical_device_features2;
    PFN_vkGetPhysicalDeviceQueueFamilyProperties get_physical_device_queue_family_properties;
    PFN_vkGetPhysicalDeviceMemoryProperties get_physical_device_memory_properties;
    PFN_vkEnumerateDeviceExtensionProperties enumerate_device_extension_properties;
    PFN_vkCreateDevice create_device;
    PFN_vkGetDeviceProcAddr get_device_proc_addr;
} VkLoaderApi;

typedef struct VkDeviceApi {
    PFN_vkDestroyDevice destroy_device;
    PFN_vkGetDeviceQueue get_device_queue;
    PFN_vkDeviceWaitIdle device_wait_idle;
    PFN_vkCreateBuffer create_buffer;
    PFN_vkDestroyBuffer destroy_buffer;
    PFN_vkGetBufferMemoryRequirements get_buffer_memory_requirements;
    PFN_vkAllocateMemory allocate_memory;
    PFN_vkFreeMemory free_memory;
    PFN_vkBindBufferMemory bind_buffer_memory;
    PFN_vkMapMemory map_memory;
    PFN_vkUnmapMemory unmap_memory;
    PFN_vkCreateShaderModule create_shader_module;
    PFN_vkDestroyShaderModule destroy_shader_module;
    PFN_vkCreateDescriptorSetLayout create_descriptor_set_layout;
    PFN_vkDestroyDescriptorSetLayout destroy_descriptor_set_layout;
    PFN_vkCreatePipelineLayout create_pipeline_layout;
    PFN_vkDestroyPipelineLayout destroy_pipeline_layout;
    PFN_vkCreateComputePipelines create_compute_pipelines;
    PFN_vkDestroyPipeline destroy_pipeline;
    PFN_vkCreateDescriptorPool create_descriptor_pool;
    PFN_vkDestroyDescriptorPool destroy_descriptor_pool;
    PFN_vkAllocateDescriptorSets allocate_descriptor_sets;
    PFN_vkUpdateDescriptorSets update_descriptor_sets;
    PFN_vkCreateCommandPool create_command_pool;
    PFN_vkDestroyCommandPool destroy_command_pool;
    PFN_vkAllocateCommandBuffers allocate_command_buffers;
    PFN_vkFreeCommandBuffers free_command_buffers;
    PFN_vkBeginCommandBuffer begin_command_buffer;
    PFN_vkEndCommandBuffer end_command_buffer;
    PFN_vkCmdBindPipeline cmd_bind_pipeline;
    PFN_vkCmdBindDescriptorSets cmd_bind_descriptor_sets;
    PFN_vkCmdPushConstants cmd_push_constants;
    PFN_vkCmdDispatch cmd_dispatch;
    PFN_vkCmdPipelineBarrier cmd_pipeline_barrier;
    PFN_vkCmdCopyBuffer cmd_copy_buffer;
    PFN_vkQueueSubmit queue_submit;
    PFN_vkCreateFence create_fence;
    PFN_vkDestroyFence destroy_fence;
    PFN_vkWaitForFences wait_for_fences;
    PFN_vkResetFences reset_fences;
    PFN_vkGetFenceStatus get_fence_status;
    PFN_vkCreateQueryPool create_query_pool;
    PFN_vkDestroyQueryPool destroy_query_pool;
    PFN_vkCmdResetQueryPool cmd_reset_query_pool;
    PFN_vkCmdWriteTimestamp cmd_write_timestamp;
    PFN_vkGetQueryPoolResults get_query_pool_results;
    PFN_vkCreateSemaphore create_semaphore;
    PFN_vkDestroySemaphore destroy_semaphore;
    PFN_vkGetMemoryFdKHR get_memory_fd_khr;
    PFN_vkGetSemaphoreFdKHR get_semaphore_fd_khr;
} VkDeviceApi;

typedef struct PhysicalDeviceRecord {
    VkPhysicalDevice handle;
    VkPhysicalDeviceProperties props;
    VkPhysicalDeviceMemoryProperties mem_props;
    uint32_t queue_family_count;
    uint32_t compute_family_index;
    uint32_t compute_queue_count;
    uint32_t compute_timestamp_valid_bits;
    int has_compute;
    int has_maintenance4_ext;
    int has_external_memory_ext;
    int has_external_memory_fd_ext;
    int has_external_semaphore_ext;
    int has_external_semaphore_fd_ext;
    int64_t total_device_local_memory;
    char driver_identity[512];
} PhysicalDeviceRecord;

typedef struct BufferEntry {
    int64_t handle;
    VkBuffer buffer;
    VkDeviceMemory memory;
    uint64_t size;
    void *mapped;
    int ref_count; /* >1 if retained by live descriptor/quarantine, freed when 0 and removed */
    int retired;   /* caller called free_buffer */
    int is_external;
} BufferEntry;

typedef struct ShaderEntry {
    int64_t handle;
    VkShaderModule module;
    uint32_t binding_count;
} ShaderEntry;

typedef struct PipelineEntry {
    int64_t handle;
    VkPipeline pipeline;
    VkPipelineLayout pipe_layout;
    VkDescriptorSetLayout desc_layout;
    uint32_t binding_count;
    uint32_t push_constant_size;
} PipelineEntry;

typedef struct DescSetEntry {
    int64_t handle;
    VkDescriptorPool pool;
    VkDescriptorSetLayout layout;
    VkDescriptorSet set;
    uint32_t binding_count;
    int64_t bound_buffers[MAX_SHADER_BINDINGS];
} DescSetEntry;

typedef struct CommandEntry {
    int64_t handle;
    VkCommandBuffer cmd;
    int64_t bound_pipeline;
    int ended;
    int needs_compute_barrier;
    uint64_t retained_bytes;
} CommandEntry;

typedef struct FenceEntry {
    int64_t handle;
    VkFence fence;
    int in_use_by_wait;
} FenceEntry;

typedef struct SemaphoreEntry {
    int64_t handle;
    VkSemaphore semaphore;
    int is_external;
} SemaphoreEntry;

typedef struct QueryPoolEntry {
    int64_t handle;
    VkQueryPool pool;
    uint32_t query_count;
} QueryPoolEntry;

typedef struct QuarantinedSubmission {
    VkCommandBuffer cmd;
    VkFence fence;
    int64_t wait_handle;
    int is_async_session_fence;
    uint64_t device_generation;
} QuarantinedSubmission;

typedef struct VulkanProviderState {
    VkLoaderApi loader;
    int loader_attempted;
    int loader_ok;

    VkInstance instance;
    uint32_t instance_api_version;

    PhysicalDeviceRecord physical_devices[MAX_PHYSICAL_DEVICES];
    uint32_t physical_device_count;

    VkDevice device;
    VkDeviceApi dev_api;
    VkQueue compute_queue;
    VkCommandPool command_pool;
    uint32_t selected_device_idx;
    int64_t selected_device_token;
    int64_t next_selected_device_token;
    uint64_t maintenance4_max_buffer_size;
    int has_maintenance4_max_buffer_size;
    int supports_external_memory_fd;
    int supports_external_semaphore_fd;

    int async_compute_session_active;
    int device_generation_quarantined;
    int64_t accepted_compute_submit_count;

    int64_t next_handle;

    BufferEntry buffers[MAX_BUFFERS];
    ShaderEntry shaders[MAX_SHADERS];
    PipelineEntry pipelines[MAX_PIPELINES];
    DescSetEntry desc_sets[MAX_DESC_SETS];
    CommandEntry commands[MAX_COMMANDS];
    FenceEntry fences[MAX_FENCES];
    SemaphoreEntry semaphores[MAX_SEMAPHORES];
    QueryPoolEntry query_pools[MAX_QUERY_POOLS];
    QuarantinedSubmission quarantined[MAX_QUARANTINED];
    uint32_t quarantined_count;
    int64_t retired_fences[MAX_RETIRED_FENCES];
    uint32_t retired_fence_count;

    char last_error[512];
    char selected_identity_v1[128];
} VulkanProviderState;

static VulkanProviderState g_vk;

static void set_last_error_locked(const char *msg) {
    if (!msg || !msg[0]) {
        g_vk.last_error[0] = '\0';
        return;
    }
    snprintf(g_vk.last_error, sizeof(g_vk.last_error), "%s", msg);
}

static int64_t alloc_handle_locked(void) {
    if (g_vk.next_handle <= 0) g_vk.next_handle = 1;
    if (g_vk.next_handle == INT64_MAX) return 0;
    return g_vk.next_handle++;
}

static const char *device_type_to_str(uint32_t device_type) {
    switch (device_type) {
    case VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU: return "discrete";
    case VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU: return "integrated";
    case VK_PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU: return "virtual";
    case VK_PHYSICAL_DEVICE_TYPE_CPU: return "cpu";
    default: return "other";
    }
}

static int64_t driver_identity_hash_str(const char *s) {
    if (!s) return 0;
    /* Match Rust driver_identity_hash over UTF-16 units (ASCII/UTF-8 BMP here) */
    int32_t hash = 0;
    const unsigned char *p = (const unsigned char *)s;
    while (*p) {
        uint32_t cp = *p++;
        if (cp >= 0x80u) {
            if ((cp & 0xE0u) == 0xC0u && p[0]) {
                cp = ((cp & 0x1Fu) << 6) | (p[0] & 0x3Fu);
                p += 1;
            } else if ((cp & 0xF0u) == 0xE0u && p[0] && p[1]) {
                cp = ((cp & 0x0Fu) << 12) | ((p[0] & 0x3Fu) << 6) | (p[1] & 0x3Fu);
                p += 2;
            } else if ((cp & 0xF8u) == 0xF0u && p[0] && p[1] && p[2]) {
                cp = ((cp & 0x07u) << 18) | ((p[0] & 0x3Fu) << 12) | ((p[1] & 0x3Fu) << 6) | (p[2] & 0x3Fu);
                p += 3;
            }
        }
        if (cp <= 0xFFFFu) {
            hash = (int32_t)((uint32_t)hash * 31u + cp);
        } else {
            uint32_t adj = cp - 0x10000u;
            uint32_t hi = 0xD800u + (adj >> 10);
            uint32_t lo = 0xDC00u + (adj & 0x3FFu);
            hash = (int32_t)((uint32_t)hash * 31u + hi);
            hash = (int32_t)((uint32_t)hash * 31u + lo);
        }
    }
    int64_t positive = (int64_t)hash & 0x7FFFFFFFLL;
    return positive == 0 ? 1 : positive;
}

/* ============================================================================
 * Vulkan Loader & Instance Discovery
 * ============================================================================ */

static void ensure_icd_env_once(void) {
#if defined(__APPLE__)
    static int checked = 0;
    if (checked) return;
    checked = 1;
    const char *icd = getenv("VK_ICD_FILENAMES");
    const char *drv = getenv("VK_DRIVER_FILES");
    if ((!icd || !icd[0]) && (!drv || !drv[0])) {
        static const char *const candidates[] = {
            "/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json",
            "/opt/homebrew/share/vulkan/icd.d/MoltenVK_icd.json",
            "/usr/local/etc/vulkan/icd.d/MoltenVK_icd.json",
            "/usr/local/share/vulkan/icd.d/MoltenVK_icd.json"
        };
        for (size_t i = 0; i < sizeof(candidates) / sizeof(candidates[0]); i++) {
            struct stat st;
            if (stat(candidates[i], &st) == 0 && S_ISREG(st.st_mode)) {
                setenv("VK_ICD_FILENAMES", candidates[i], 0);
                break;
            }
        }
    }
#elif defined(__linux__)
    static int checked = 0;
    if (checked) return;
    checked = 1;
    const char *icd = getenv("VK_ICD_FILENAMES");
    const char *drv = getenv("VK_DRIVER_FILES");
    struct stat st;
    if ((!icd || !icd[0]) && (!drv || !drv[0]) && stat("/dev/nvidia0", &st) == 0) {
        static const char *const candidates[] = {
            "/usr/share/vulkan/icd.d/nvidia_icd.json",
            "/etc/vulkan/icd.d/nvidia_icd.json"
        };
        for (size_t i = 0; i < sizeof(candidates) / sizeof(candidates[0]); i++) {
            if (stat(candidates[i], &st) == 0 && S_ISREG(st.st_mode)) {
                setenv("VK_ICD_FILENAMES", candidates[i], 0);
                break;
            }
        }
    }
#endif
}

#define LOAD_VK_GLOBAL_FN(field, name) \
    do { \
        PFN_vkVoidFunction fn_ = g_vk.loader.get_instance_proc_addr(NULL, (name)); \
        memcpy(&g_vk.loader.field, &fn_, sizeof(fn_)); \
    } while (0)

#define LOAD_VK_INST_FN(field, name) \
    do { \
        PFN_vkVoidFunction fn_ = g_vk.loader.get_instance_proc_addr(g_vk.instance, (name)); \
        memcpy(&g_vk.loader.field, &fn_, sizeof(fn_)); \
    } while (0)

#define LOAD_VK_DEV_FN(api, dev, field, name) \
    do { \
        PFN_vkVoidFunction fn_ = g_vk.loader.get_device_proc_addr((dev), (name)); \
        memcpy(&(api)->field, &fn_, sizeof(fn_)); \
    } while (0)

static int ensure_loader_locked(void) {
    if (g_vk.loader_ok) return 1;
    if (g_vk.loader_attempted) return 0;
    g_vk.loader_attempted = 1;
    ensure_icd_env_once();

#ifdef _WIN32
    static const char *const candidates[] = {"vulkan-1.dll"};
#elif defined(__APPLE__)
    static const char *const candidates[] = {
        "libvulkan.1.dylib", "libvulkan.dylib",
        "/opt/homebrew/lib/libvulkan.1.dylib", "/opt/homebrew/lib/libvulkan.dylib",
        "/usr/local/lib/libvulkan.1.dylib", "/usr/local/lib/libvulkan.dylib"
    };
#else
    static const char *const candidates[] = {"libvulkan.so.1", "libvulkan.so"};
#endif

    void *lib = NULL;
    for (size_t i = 0; i < sizeof(candidates) / sizeof(candidates[0]); i++) {
        lib = vk_dl_open(candidates[i]);
        if (lib) break;
    }
    if (!lib) {
        set_last_error_locked("Failed to load Vulkan loader library");
        return 0;
    }
    void *sym = vk_dl_sym(lib, "vkGetInstanceProcAddr");
    if (!sym) {
        vk_dl_close(lib);
        set_last_error_locked("Vulkan loader missing vkGetInstanceProcAddr");
        return 0;
    }
    g_vk.loader.lib = lib;
    memcpy(&g_vk.loader.get_instance_proc_addr, &sym, sizeof(sym));
    LOAD_VK_GLOBAL_FN(enumerate_instance_version, "vkEnumerateInstanceVersion");
    LOAD_VK_GLOBAL_FN(create_instance, "vkCreateInstance");
    if (!g_vk.loader.create_instance) {
        vk_dl_close(lib);
        memset(&g_vk.loader, 0, sizeof(g_vk.loader));
        set_last_error_locked("Vulkan loader missing vkCreateInstance");
        return 0;
    }
    g_vk.loader_ok = 1;
    return 1;
}

static int ensure_instance_and_devices_locked(void) {
    if (!ensure_loader_locked()) return 0;
    if (g_vk.instance) return 1;

    uint32_t inst_ver = VK_API_VERSION_1_0;
    if (g_vk.loader.enumerate_instance_version) {
        uint32_t queried = 0;
        if (g_vk.loader.enumerate_instance_version(&queried) == VK_SUCCESS) {
            if (queried >= VK_API_VERSION_1_2) inst_ver = VK_API_VERSION_1_2;
            else if (queried >= VK_API_VERSION_1_1) inst_ver = VK_API_VERSION_1_1;
        }
    }

    VkApplicationInfo app;
    memset(&app, 0, sizeof(app));
    app.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO;
    app.pApplicationName = "Simple Language";
    app.applicationVersion = VK_MAKE_VERSION(1, 0, 0);
    app.pEngineName = "Simple Runtime";
    app.engineVersion = VK_MAKE_VERSION(1, 0, 0);
    app.apiVersion = inst_ver;

    VkInstanceCreateInfo ici;
    memset(&ici, 0, sizeof(ici));
    ici.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO;
    ici.pApplicationInfo = &app;

    VkInstance inst = NULL;
    VkResult res = g_vk.loader.create_instance(&ici, NULL, &inst);
    if (res != VK_SUCCESS || !inst) {
        char msg[128];
        snprintf(msg, sizeof(msg), "vkCreateInstance failed (%d)", (int)res);
        set_last_error_locked(msg);
        return 0;
    }
    g_vk.instance = inst;
    g_vk.instance_api_version = inst_ver;

    LOAD_VK_INST_FN(destroy_instance, "vkDestroyInstance");
    LOAD_VK_INST_FN(enumerate_physical_devices, "vkEnumeratePhysicalDevices");
    LOAD_VK_INST_FN(get_physical_device_properties, "vkGetPhysicalDeviceProperties");
    LOAD_VK_INST_FN(get_physical_device_properties2, "vkGetPhysicalDeviceProperties2");
    if (!g_vk.loader.get_physical_device_properties2)
        LOAD_VK_INST_FN(get_physical_device_properties2, "vkGetPhysicalDeviceProperties2KHR");
    LOAD_VK_INST_FN(get_physical_device_features2, "vkGetPhysicalDeviceFeatures2");
    if (!g_vk.loader.get_physical_device_features2)
        LOAD_VK_INST_FN(get_physical_device_features2, "vkGetPhysicalDeviceFeatures2KHR");
    LOAD_VK_INST_FN(get_physical_device_queue_family_properties, "vkGetPhysicalDeviceQueueFamilyProperties");
    LOAD_VK_INST_FN(get_physical_device_memory_properties, "vkGetPhysicalDeviceMemoryProperties");
    LOAD_VK_INST_FN(enumerate_device_extension_properties, "vkEnumerateDeviceExtensionProperties");
    LOAD_VK_INST_FN(create_device, "vkCreateDevice");
    LOAD_VK_INST_FN(get_device_proc_addr, "vkGetDeviceProcAddr");

    if (!g_vk.loader.enumerate_physical_devices || !g_vk.loader.get_physical_device_properties ||
        !g_vk.loader.get_physical_device_queue_family_properties ||
        !g_vk.loader.get_physical_device_memory_properties ||
        !g_vk.loader.create_device || !g_vk.loader.get_device_proc_addr) {
        set_last_error_locked("Vulkan instance missing required functions");
        if (g_vk.loader.destroy_instance) g_vk.loader.destroy_instance(g_vk.instance, NULL);
        g_vk.instance = NULL;
        return 0;
    }

    uint32_t count = 0;
    res = g_vk.loader.enumerate_physical_devices(g_vk.instance, &count, NULL);
    if (res != VK_SUCCESS || count == 0) {
        g_vk.physical_device_count = 0;
        return 1;
    }
    if (count > MAX_PHYSICAL_DEVICES) count = MAX_PHYSICAL_DEVICES;
    VkPhysicalDevice raw_devs[MAX_PHYSICAL_DEVICES];
    res = g_vk.loader.enumerate_physical_devices(g_vk.instance, &count, raw_devs);
    if (res != VK_SUCCESS && res != 5 /* VK_INCOMPLETE */) {
        char msg[128];
        snprintf(msg, sizeof(msg), "vkEnumeratePhysicalDevices failed (%d)", (int)res);
        set_last_error_locked(msg);
        return 0;
    }

    g_vk.physical_device_count = count;
    for (uint32_t i = 0; i < count; i++) {
        PhysicalDeviceRecord *rec = &g_vk.physical_devices[i];
        memset(rec, 0, sizeof(*rec));
        rec->handle = raw_devs[i];
        g_vk.loader.get_physical_device_properties(raw_devs[i], &rec->props);
        g_vk.loader.get_physical_device_memory_properties(raw_devs[i], &rec->mem_props);

        int64_t total_mem = 0;
        for (uint32_t h = 0; h < rec->mem_props.memoryHeapCount && h < 16; h++) {
            if (rec->mem_props.memoryHeaps[h].flags & 0x1u) {
                if (rec->mem_props.memoryHeaps[h].size <= (uint64_t)(INT64_MAX - total_mem))
                    total_mem += (int64_t)rec->mem_props.memoryHeaps[h].size;
            }
        }
        rec->total_device_local_memory = total_mem;

        uint32_t qcount = 0;
        g_vk.loader.get_physical_device_queue_family_properties(raw_devs[i], &qcount, NULL);
        rec->queue_family_count = qcount;
        if (qcount > 0) {
            uint32_t qcap = qcount > 64 ? 64 : qcount;
            VkQueueFamilyProperties qprops[64];
            g_vk.loader.get_physical_device_queue_family_properties(raw_devs[i], &qcap, qprops);
            /* Prefer compute-only queue, else any compute queue */
            int best_q = -1;
            for (uint32_t q = 0; q < qcap; q++) {
                if ((qprops[q].queueFlags & VK_QUEUE_COMPUTE_BIT) && qprops[q].queueCount > 0) {
                    if (!(qprops[q].queueFlags & VK_QUEUE_GRAPHICS_BIT)) {
                        best_q = (int)q;
                        break;
                    }
                    if (best_q < 0) best_q = (int)q;
                }
            }
            if (best_q >= 0) {
                rec->has_compute = 1;
                rec->compute_family_index = (uint32_t)best_q;
                rec->compute_queue_count = qprops[best_q].queueCount;
                rec->compute_timestamp_valid_bits = qprops[best_q].timestampValidBits;
            }
        }

        if (g_vk.loader.enumerate_device_extension_properties) {
            uint32_t ext_count = 0;
            if (g_vk.loader.enumerate_device_extension_properties(raw_devs[i], NULL, &ext_count, NULL) == VK_SUCCESS && ext_count > 0) {
                VkExtensionProperties *exts = (VkExtensionProperties *)calloc(ext_count, sizeof(VkExtensionProperties));
                if (exts) {
                    if (g_vk.loader.enumerate_device_extension_properties(raw_devs[i], NULL, &ext_count, exts) == VK_SUCCESS) {
                        for (uint32_t e = 0; e < ext_count; e++) {
                            if (strcmp(exts[e].extensionName, "VK_KHR_maintenance4") == 0) {
                                rec->has_maintenance4_ext = 1;
                            } else if (strcmp(exts[e].extensionName, "VK_KHR_external_memory") == 0) {
                                rec->has_external_memory_ext = 1;
                            } else if (strcmp(exts[e].extensionName, "VK_KHR_external_memory_fd") == 0) {
                                rec->has_external_memory_fd_ext = 1;
                            } else if (strcmp(exts[e].extensionName, "VK_KHR_external_semaphore") == 0) {
                                rec->has_external_semaphore_ext = 1;
                            } else if (strcmp(exts[e].extensionName, "VK_KHR_external_semaphore_fd") == 0) {
                                rec->has_external_semaphore_fd_ext = 1;
                            }
                        }
                    }
                    free(exts);
                }
            }
        }

        rec->props.deviceName[255] = '\0';
        snprintf(rec->driver_identity, sizeof(rec->driver_identity),
                 "%s|vendor=%08x|device=%08x|driver=%08x|api=%08x",
                 rec->props.deviceName,
                 rec->props.vendorID,
                 rec->props.deviceID,
                 rec->props.driverVersion,
                 rec->props.apiVersion);
    }
    return 1;
}

static int64_t compute_device_score(const PhysicalDeviceRecord *rec) {
    if (!rec->has_compute) return -1;
    int64_t score = 0;
    switch (rec->props.deviceType) {
    case VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU: score += 1000; break;
    case VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU: score += 500; break;
    case VK_PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU: score += 200; break;
    case VK_PHYSICAL_DEVICE_TYPE_CPU: score += 100; break;
    default: score += 10; break;
    }
    score += (int64_t)(rec->props.limits.maxComputeWorkGroupInvocations / 100u);
    return score;
}

static int has_live_device_resources_locked(void) {
    if (g_vk.device_generation_quarantined || g_vk.async_compute_session_active || g_vk.quarantined_count > 0)
        return 1;
    for (size_t i = 0; i < MAX_BUFFERS; i++) if (g_vk.buffers[i].handle > 0) return 1;
    for (size_t i = 0; i < MAX_SHADERS; i++) if (g_vk.shaders[i].handle > 0) return 1;
    for (size_t i = 0; i < MAX_PIPELINES; i++) if (g_vk.pipelines[i].handle > 0) return 1;
    for (size_t i = 0; i < MAX_DESC_SETS; i++) if (g_vk.desc_sets[i].handle > 0) return 1;
    for (size_t i = 0; i < MAX_COMMANDS; i++) if (g_vk.commands[i].handle > 0) return 1;
    for (size_t i = 0; i < MAX_FENCES; i++) if (g_vk.fences[i].handle > 0) return 1;
    for (size_t i = 0; i < MAX_SEMAPHORES; i++) if (g_vk.semaphores[i].handle > 0) return 1;
    for (size_t i = 0; i < MAX_QUERY_POOLS; i++) if (g_vk.query_pools[i].handle > 0) return 1;
    return 0;
}

static void destroy_current_device_locked(void) {
    if (!g_vk.device) return;
    if (g_vk.dev_api.device_wait_idle) g_vk.dev_api.device_wait_idle(g_vk.device);
    if (g_vk.command_pool && g_vk.dev_api.destroy_command_pool) {
        g_vk.dev_api.destroy_command_pool(g_vk.device, g_vk.command_pool, NULL);
        g_vk.command_pool = VK_NULL_HANDLE;
    }
    if (g_vk.dev_api.destroy_device) g_vk.dev_api.destroy_device(g_vk.device, NULL);
    g_vk.device = NULL;
    g_vk.compute_queue = NULL;
    g_vk.selected_device_token = 0;
    g_vk.has_maintenance4_max_buffer_size = 0;
    g_vk.maintenance4_max_buffer_size = 0;
    g_vk.supports_external_memory_fd = 0;
    g_vk.supports_external_semaphore_fd = 0;
    memset(&g_vk.dev_api, 0, sizeof(g_vk.dev_api));
}

static int create_device_for_index_locked(uint32_t idx) {
    if (idx >= g_vk.physical_device_count) {
        set_last_error_locked("Physical device index out of range");
        return 0;
    }
    const PhysicalDeviceRecord *rec = &g_vk.physical_devices[idx];
    if (!rec->has_compute) {
        set_last_error_locked("Selected physical device has no compute queue family");
        return 0;
    }
    if (g_vk.next_selected_device_token <= 0) g_vk.next_selected_device_token = 1;
    if (g_vk.next_selected_device_token == INT64_MAX) {
        set_last_error_locked("selected Vulkan device generation exhausted");
        return 0;
    }

    float priority = 1.0f;
    VkDeviceQueueCreateInfo qci;
    memset(&qci, 0, sizeof(qci));
    qci.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO;
    qci.queueFamilyIndex = rec->compute_family_index;
    qci.queueCount = 1;
    qci.pQueuePriorities = &priority;

    const char *base_exts[8];
    uint32_t base_ext_count = 0;
#ifndef _WIN32
    if (rec->has_external_memory_ext)
        base_exts[base_ext_count++] = "VK_KHR_external_memory";
    if (rec->has_external_memory_fd_ext)
        base_exts[base_ext_count++] = "VK_KHR_external_memory_fd";
    if (rec->has_external_semaphore_ext)
        base_exts[base_ext_count++] = "VK_KHR_external_semaphore";
    if (rec->has_external_semaphore_fd_ext)
        base_exts[base_ext_count++] = "VK_KHR_external_semaphore_fd";
#endif
    const char *exts[8];
    uint32_t ext_count = 0;
    for (uint32_t i = 0; i < base_ext_count; i++) {
        exts[ext_count++] = base_exts[i];
    }
    int query_m4 = 0;
    int m4_ext_added = 0;
    VkPhysicalDeviceMaintenance4Features m4_feat;
    memset(&m4_feat, 0, sizeof(m4_feat));
    m4_feat.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MAINTENANCE_4_FEATURES;

    uint32_t usable_core = (g_vk.instance_api_version < rec->props.apiVersion
                            ? g_vk.instance_api_version : rec->props.apiVersion) & ~0xFFFu;
    if (rec->has_maintenance4_ext && usable_core >= VK_API_VERSION_1_1 && g_vk.loader.get_physical_device_features2) {
        VkPhysicalDeviceFeatures2 f2;
        memset(&f2, 0, sizeof(f2));
        f2.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2;
        f2.pNext = &m4_feat;
        g_vk.loader.get_physical_device_features2(rec->handle, &f2);
        if (m4_feat.maintenance4 == VK_TRUE) {
            exts[ext_count++] = "VK_KHR_maintenance4";
            m4_ext_added = 1;
            query_m4 = 1;
        }
    } else if (rec->props.apiVersion >= VK_API_VERSION_1_3 && usable_core >= VK_API_VERSION_1_1) {
        query_m4 = 1;
    }

    VkDeviceCreateInfo dci;
    memset(&dci, 0, sizeof(dci));
    dci.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO;
    dci.pNext = m4_ext_added ? &m4_feat : NULL;
    dci.queueCreateInfoCount = 1;
    dci.pQueueCreateInfos = &qci;
    dci.enabledExtensionCount = ext_count;
    dci.ppEnabledExtensionNames = ext_count > 0 ? exts : NULL;

    VkDevice dev = NULL;
    int ext_enabled = base_ext_count > 0;
    VkResult res = g_vk.loader.create_device(rec->handle, &dci, NULL, &dev);
    if (res != VK_SUCCESS && m4_ext_added) {
        /* Fallback without maintenance4 extension if driver rejected it */
        dci.pNext = NULL;
        dci.enabledExtensionCount = base_ext_count;
        dci.ppEnabledExtensionNames = base_ext_count > 0 ? base_exts : NULL;
        query_m4 = 0;
        res = g_vk.loader.create_device(rec->handle, &dci, NULL, &dev);
    }
    if (res != VK_SUCCESS && base_ext_count > 0) {
        /* Fallback without optional external-interop extensions if driver rejected them */
        dci.pNext = NULL;
        dci.enabledExtensionCount = 0;
        dci.ppEnabledExtensionNames = NULL;
        ext_enabled = 0;
        res = g_vk.loader.create_device(rec->handle, &dci, NULL, &dev);
    }
    if (res != VK_SUCCESS || !dev) {
        char msg[128];
        snprintf(msg, sizeof(msg), "vkCreateDevice(%s): VkResult (%d)", rec->props.deviceName, (int)res);
        set_last_error_locked(msg);
        return 0;
    }

    VkDeviceApi api;
    memset(&api, 0, sizeof(api));
    LOAD_VK_DEV_FN(&api, dev, destroy_device, "vkDestroyDevice");
    LOAD_VK_DEV_FN(&api, dev, get_device_queue, "vkGetDeviceQueue");
    LOAD_VK_DEV_FN(&api, dev, device_wait_idle, "vkDeviceWaitIdle");
    LOAD_VK_DEV_FN(&api, dev, create_buffer, "vkCreateBuffer");
    LOAD_VK_DEV_FN(&api, dev, destroy_buffer, "vkDestroyBuffer");
    LOAD_VK_DEV_FN(&api, dev, get_buffer_memory_requirements, "vkGetBufferMemoryRequirements");
    LOAD_VK_DEV_FN(&api, dev, allocate_memory, "vkAllocateMemory");
    LOAD_VK_DEV_FN(&api, dev, free_memory, "vkFreeMemory");
    LOAD_VK_DEV_FN(&api, dev, bind_buffer_memory, "vkBindBufferMemory");
    LOAD_VK_DEV_FN(&api, dev, map_memory, "vkMapMemory");
    LOAD_VK_DEV_FN(&api, dev, unmap_memory, "vkUnmapMemory");
    LOAD_VK_DEV_FN(&api, dev, create_shader_module, "vkCreateShaderModule");
    LOAD_VK_DEV_FN(&api, dev, destroy_shader_module, "vkDestroyShaderModule");
    LOAD_VK_DEV_FN(&api, dev, create_descriptor_set_layout, "vkCreateDescriptorSetLayout");
    LOAD_VK_DEV_FN(&api, dev, destroy_descriptor_set_layout, "vkDestroyDescriptorSetLayout");
    LOAD_VK_DEV_FN(&api, dev, create_pipeline_layout, "vkCreatePipelineLayout");
    LOAD_VK_DEV_FN(&api, dev, destroy_pipeline_layout, "vkDestroyPipelineLayout");
    LOAD_VK_DEV_FN(&api, dev, create_compute_pipelines, "vkCreateComputePipelines");
    LOAD_VK_DEV_FN(&api, dev, destroy_pipeline, "vkDestroyPipeline");
    LOAD_VK_DEV_FN(&api, dev, create_descriptor_pool, "vkCreateDescriptorPool");
    LOAD_VK_DEV_FN(&api, dev, destroy_descriptor_pool, "vkDestroyDescriptorPool");
    LOAD_VK_DEV_FN(&api, dev, allocate_descriptor_sets, "vkAllocateDescriptorSets");
    LOAD_VK_DEV_FN(&api, dev, update_descriptor_sets, "vkUpdateDescriptorSets");
    LOAD_VK_DEV_FN(&api, dev, create_command_pool, "vkCreateCommandPool");
    LOAD_VK_DEV_FN(&api, dev, destroy_command_pool, "vkDestroyCommandPool");
    LOAD_VK_DEV_FN(&api, dev, allocate_command_buffers, "vkAllocateCommandBuffers");
    LOAD_VK_DEV_FN(&api, dev, free_command_buffers, "vkFreeCommandBuffers");
    LOAD_VK_DEV_FN(&api, dev, begin_command_buffer, "vkBeginCommandBuffer");
    LOAD_VK_DEV_FN(&api, dev, end_command_buffer, "vkEndCommandBuffer");
    LOAD_VK_DEV_FN(&api, dev, cmd_bind_pipeline, "vkCmdBindPipeline");
    LOAD_VK_DEV_FN(&api, dev, cmd_bind_descriptor_sets, "vkCmdBindDescriptorSets");
    LOAD_VK_DEV_FN(&api, dev, cmd_push_constants, "vkCmdPushConstants");
    LOAD_VK_DEV_FN(&api, dev, cmd_dispatch, "vkCmdDispatch");
    LOAD_VK_DEV_FN(&api, dev, cmd_pipeline_barrier, "vkCmdPipelineBarrier");
    LOAD_VK_DEV_FN(&api, dev, cmd_copy_buffer, "vkCmdCopyBuffer");
    LOAD_VK_DEV_FN(&api, dev, queue_submit, "vkQueueSubmit");
    LOAD_VK_DEV_FN(&api, dev, create_fence, "vkCreateFence");
    LOAD_VK_DEV_FN(&api, dev, destroy_fence, "vkDestroyFence");
    LOAD_VK_DEV_FN(&api, dev, wait_for_fences, "vkWaitForFences");
    LOAD_VK_DEV_FN(&api, dev, reset_fences, "vkResetFences");
    LOAD_VK_DEV_FN(&api, dev, get_fence_status, "vkGetFenceStatus");
    LOAD_VK_DEV_FN(&api, dev, create_query_pool, "vkCreateQueryPool");
    LOAD_VK_DEV_FN(&api, dev, destroy_query_pool, "vkDestroyQueryPool");
    LOAD_VK_DEV_FN(&api, dev, cmd_reset_query_pool, "vkCmdResetQueryPool");
    LOAD_VK_DEV_FN(&api, dev, cmd_write_timestamp, "vkCmdWriteTimestamp");
    LOAD_VK_DEV_FN(&api, dev, get_query_pool_results, "vkGetQueryPoolResults");
    LOAD_VK_DEV_FN(&api, dev, create_semaphore, "vkCreateSemaphore");
    LOAD_VK_DEV_FN(&api, dev, destroy_semaphore, "vkDestroySemaphore");
#ifdef _WIN32
    (void)ext_enabled; /* fd interop is non-Windows only */
#else
    if (ext_enabled && rec->has_external_memory_fd_ext)
        LOAD_VK_DEV_FN(&api, dev, get_memory_fd_khr, "vkGetMemoryFdKHR");
    if (ext_enabled && rec->has_external_semaphore_fd_ext)
        LOAD_VK_DEV_FN(&api, dev, get_semaphore_fd_khr, "vkGetSemaphoreFdKHR");
#endif

    if (!api.destroy_device || !api.get_device_queue || !api.device_wait_idle ||
        !api.create_buffer || !api.destroy_buffer || !api.get_buffer_memory_requirements ||
        !api.allocate_memory || !api.free_memory || !api.bind_buffer_memory ||
        !api.map_memory || !api.unmap_memory || !api.create_shader_module ||
        !api.destroy_shader_module || !api.create_descriptor_set_layout ||
        !api.destroy_descriptor_set_layout || !api.create_pipeline_layout ||
        !api.destroy_pipeline_layout || !api.create_compute_pipelines ||
        !api.destroy_pipeline || !api.create_descriptor_pool ||
        !api.destroy_descriptor_pool || !api.allocate_descriptor_sets ||
        !api.update_descriptor_sets || !api.create_command_pool ||
        !api.destroy_command_pool || !api.allocate_command_buffers ||
        !api.free_command_buffers || !api.begin_command_buffer ||
        !api.end_command_buffer || !api.cmd_bind_pipeline ||
        !api.cmd_bind_descriptor_sets || !api.cmd_push_constants ||
        !api.cmd_dispatch || !api.cmd_pipeline_barrier || !api.queue_submit ||
        !api.create_fence || !api.destroy_fence || !api.wait_for_fences ||
        !api.get_fence_status) {
        if (api.destroy_device) api.destroy_device(dev, NULL);
        set_last_error_locked("Vulkan logical device missing required functions");
        return 0;
    }

    VkQueue queue = NULL;
    api.get_device_queue(dev, rec->compute_family_index, 0, &queue);
    if (!queue) {
        api.destroy_device(dev, NULL);
        set_last_error_locked("vkGetDeviceQueue returned NULL");
        return 0;
    }

    VkCommandPoolCreateInfo cpci;
    memset(&cpci, 0, sizeof(cpci));
    cpci.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO;
    cpci.flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;
    cpci.queueFamilyIndex = rec->compute_family_index;

    VkCommandPool pool = VK_NULL_HANDLE;
    res = api.create_command_pool(dev, &cpci, NULL, &pool);
    if (res != VK_SUCCESS || pool == VK_NULL_HANDLE) {
        api.destroy_device(dev, NULL);
        set_last_error_locked("vkCreateCommandPool failed");
        return 0;
    }

    g_vk.device = dev;
    g_vk.dev_api = api;
    g_vk.compute_queue = queue;
    g_vk.command_pool = pool;
    g_vk.selected_device_idx = idx;
    g_vk.selected_device_token = g_vk.next_selected_device_token++;
    g_vk.has_maintenance4_max_buffer_size = 0;
    g_vk.maintenance4_max_buffer_size = 0;
#ifndef _WIN32
    g_vk.supports_external_memory_fd =
        (ext_enabled && rec->has_external_memory_fd_ext && api.get_memory_fd_khr != NULL) ? 1 : 0;
    g_vk.supports_external_semaphore_fd =
        (ext_enabled && rec->has_external_semaphore_fd_ext && api.get_semaphore_fd_khr != NULL &&
         api.create_semaphore != NULL && api.destroy_semaphore != NULL) ? 1 : 0;
#else
    (void)ext_enabled;  /* FD interop is POSIX-only */
    g_vk.supports_external_memory_fd = 0;
    g_vk.supports_external_semaphore_fd = 0;
#endif

    if (query_m4 && g_vk.loader.get_physical_device_properties2) {
        VkPhysicalDeviceMaintenance4Properties m4_props;
        VkPhysicalDeviceProperties2 p2;
        memset(&m4_props, 0, sizeof(m4_props));
        memset(&p2, 0, sizeof(p2));
        m4_props.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MAINTENANCE_4_PROPERTIES;
        p2.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2;
        p2.pNext = &m4_props;
        g_vk.loader.get_physical_device_properties2(rec->handle, &p2);
        if (m4_props.maxBufferSize != 0) {
            g_vk.has_maintenance4_max_buffer_size = 1;
            g_vk.maintenance4_max_buffer_size = m4_props.maxBufferSize;
        }
    }
    set_last_error_locked("");
    return 1;
}

static const PhysicalDeviceRecord *selected_physical_owner_locked(int64_t expected_token) {
    if (expected_token <= 0 || expected_token != g_vk.selected_device_token ||
        g_vk.device_generation_quarantined || !g_vk.device || !g_vk.instance ||
        g_vk.selected_device_idx >= g_vk.physical_device_count) {
        return NULL;
    }
    const PhysicalDeviceRecord *rec = &g_vk.physical_devices[g_vk.selected_device_idx];
    if (rec->props.deviceType != VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU &&
        rec->props.deviceType != VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU) {
        return NULL;
    }
    return rec;
}

/* ============================================================================
 * Lookup helpers
 * ============================================================================ */

static BufferEntry *find_buffer_locked(int64_t handle) {
    if (handle <= 0) return NULL;
    for (size_t i = 0; i < MAX_BUFFERS; i++) {
        if (g_vk.buffers[i].handle == handle && !g_vk.buffers[i].retired)
            return &g_vk.buffers[i];
    }
    return NULL;
}

static ShaderEntry *find_shader_locked(int64_t handle) {
    if (handle <= 0) return NULL;
    for (size_t i = 0; i < MAX_SHADERS; i++) {
        if (g_vk.shaders[i].handle == handle) return &g_vk.shaders[i];
    }
    return NULL;
}

static PipelineEntry *find_pipeline_locked(int64_t handle) {
    if (handle <= 0) return NULL;
    for (size_t i = 0; i < MAX_PIPELINES; i++) {
        if (g_vk.pipelines[i].handle == handle) return &g_vk.pipelines[i];
    }
    return NULL;
}

static DescSetEntry *find_desc_set_locked(int64_t handle) {
    if (handle <= 0) return NULL;
    for (size_t i = 0; i < MAX_DESC_SETS; i++) {
        if (g_vk.desc_sets[i].handle == handle) return &g_vk.desc_sets[i];
    }
    return NULL;
}

static CommandEntry *find_command_locked(int64_t handle) {
    if (handle <= 0) return NULL;
    for (size_t i = 0; i < MAX_COMMANDS; i++) {
        if (g_vk.commands[i].handle == handle) return &g_vk.commands[i];
    }
    return NULL;
}

static FenceEntry *find_fence_locked(int64_t handle) {
    if (handle <= 0) return NULL;
    for (size_t i = 0; i < MAX_FENCES; i++) {
        if (g_vk.fences[i].handle == handle) return &g_vk.fences[i];
    }
    return NULL;
}

static SemaphoreEntry *find_semaphore_locked(int64_t handle) {
    if (handle <= 0) return NULL;
    for (size_t i = 0; i < MAX_SEMAPHORES; i++) {
        if (g_vk.semaphores[i].handle == handle) return &g_vk.semaphores[i];
    }
    return NULL;
}

static QueryPoolEntry *find_query_pool_locked(int64_t handle) {
    if (handle <= 0) return NULL;
    for (size_t i = 0; i < MAX_QUERY_POOLS; i++) {
        if (g_vk.query_pools[i].handle == handle) return &g_vk.query_pools[i];
    }
    return NULL;
}

static void clean_quarantined_compute_locked(void) {
    for (uint32_t i = 0; i < g_vk.quarantined_count; i++) {
        QuarantinedSubmission *q = &g_vk.quarantined[i];
        if (q->wait_handle > 0 && g_vk.retired_fence_count < MAX_RETIRED_FENCES) {
            g_vk.retired_fences[g_vk.retired_fence_count++] = q->wait_handle;
        }
        if (g_vk.device && q->cmd) {
            g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &q->cmd);
        }
        if (g_vk.device && q->fence != VK_NULL_HANDLE) {
            g_vk.dev_api.destroy_fence(g_vk.device, q->fence, NULL);
        }
    }
    g_vk.quarantined_count = 0;
}

/* ============================================================================
 * SPIR-V OpDecorate DescriptorSet / Binding parser
 * ============================================================================ */

static int parse_spirv_storage_bindings(const uint32_t *words, size_t word_count, uint32_t *out_binding_count) {
    if (!words || word_count < 5 || words[0] != 0x07230203u) return 0;

    typedef struct {
        uint32_t target;
        uint32_t binding;
        uint32_t desc_set;
        int has_binding;
        int has_set;
    } SpirvTarget;

    SpirvTarget targets[MAX_SHADER_BINDINGS * 2];
    size_t target_count = 0;

    size_t off = 5;
    while (off < word_count) {
        uint32_t instr = words[off];
        uint32_t wc = instr >> 16;
        uint32_t op = instr & 0xFFFFu;
        if (wc == 0 || off + wc > word_count) return 0;
        /* OpDecorate (71): %target, decoration (33=Binding, 34=DescriptorSet), literal */
        if (op == 71 && wc >= 3) {
            uint32_t dec = words[off + 2];
            if (dec == 33 || dec == 34) {
                if (wc != 4) return 0;
                uint32_t tgt = words[off + 1];
                uint32_t lit = words[off + 3];
                size_t found = target_count;
                for (size_t k = 0; k < target_count; k++) {
                    if (targets[k].target == tgt) { found = k; break; }
                }
                if (found == target_count) {
                    if (target_count >= sizeof(targets) / sizeof(targets[0])) return 0;
                    targets[target_count].target = tgt;
                    targets[target_count].binding = 0;
                    targets[target_count].desc_set = 0;
                    targets[target_count].has_binding = 0;
                    targets[target_count].has_set = 0;
                    target_count++;
                }
                if (dec == 33) {
                    targets[found].binding = lit;
                    targets[found].has_binding = 1;
                } else {
                    targets[found].desc_set = lit;
                    targets[found].has_set = 1;
                }
            }
        }
        off += wc;
    }

    uint32_t present_mask = 0;
    uint32_t num_bindings = 0;
    for (size_t k = 0; k < target_count; k++) {
        if (!targets[k].has_binding) continue;
        if (targets[k].has_set && targets[k].desc_set != 0) return 0;
        uint32_t b = targets[k].binding;
        if (b >= MAX_SHADER_BINDINGS) return 0;
        if (present_mask & (1u << b)) return 0;
        present_mask |= (1u << b);
        num_bindings++;
    }
    if (num_bindings == 0) {
        *out_binding_count = 1;
        return 1;
    }
    for (uint32_t b = 0; b < num_bindings; b++) {
        if (!(present_mask & (1u << b))) return 0;
    }
    *out_binding_count = num_bindings;
    return 1;
}

/* ============================================================================
 * Provider Identity & Availability & Init/Shutdown
 * ============================================================================ */

SPL_VK_EXPORT int64_t rt_simple_gpu_provider_abi_version(void) {
    return SIMPLE_GPU_PROVIDER_ABI_V1;
}

SPL_VK_EXPORT int64_t rt_simple_gpu_provider_backend_bits(void) {
    return SIMPLE_GPU_BACKEND_VULKAN;
}

SPL_VK_EXPORT int64_t rt_vulkan_provider_is_available(void) {
    lock_state();
    int ok = ensure_loader_locked();
    unlock_state();
    return ok ? 1 : 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_is_available(void) {
    return rt_vulkan_provider_is_available();
}

SPL_VK_EXPORT int32_t rt_vk_provider_available(void) {
    return rt_vulkan_provider_is_available() ? 1 : 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_provider_device_count(void) {
    lock_state();
    if (!ensure_instance_and_devices_locked()) {
        unlock_state();
        return 0;
    }
    int64_t count = (int64_t)g_vk.physical_device_count;
    unlock_state();
    return count;
}

SPL_VK_EXPORT int64_t rt_vulkan_device_count(void) {
    return rt_vulkan_provider_device_count();
}

SPL_VK_EXPORT int64_t rt_vulkan_init(void) {
    lock_state();
    if (g_vk.device_generation_quarantined) {
        set_last_error_locked("init: quarantined device generation requires process restart");
        unlock_state();
        return 0;
    }
    if (g_vk.device) {
        unlock_state();
        return 1;
    }
    if (!ensure_instance_and_devices_locked()) {
        unlock_state();
        return 0;
    }
    if (g_vk.physical_device_count == 0) {
        set_last_error_locked("No Vulkan physical devices found");
        unlock_state();
        return 0;
    }
    int best_idx = -1;
    int64_t best_score = -1;
    for (uint32_t i = 0; i < g_vk.physical_device_count; i++) {
        int64_t score = compute_device_score(&g_vk.physical_devices[i]);
        if (score > best_score) {
            best_score = score;
            best_idx = (int)i;
        }
    }
    if (best_idx < 0) {
        set_last_error_locked("No compute-capable Vulkan physical device found");
        unlock_state();
        return 0;
    }
    int ok = create_device_for_index_locked((uint32_t)best_idx);
    unlock_state();
    return ok ? 1 : 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_shutdown(void) {
    lock_state();
    if (g_vk.device_generation_quarantined) {
        set_last_error_locked("shutdown: device owners remain quarantined until process exit");
        unlock_state();
        return 0;
    }
    if (g_vk.async_compute_session_active) {
        set_last_error_locked("shutdown: async compute session is still active");
        unlock_state();
        return 0;
    }
    if (g_vk.device) {
        if (g_vk.dev_api.device_wait_idle(g_vk.device) != VK_SUCCESS) {
            set_last_error_locked("shutdown wait_idle failed");
            unlock_state();
            return 0;
        }
        clean_quarantined_compute_locked();
        for (size_t i = 0; i < MAX_COMMANDS; i++) {
            if (g_vk.commands[i].handle > 0) {
                g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &g_vk.commands[i].cmd);
                memset(&g_vk.commands[i], 0, sizeof(g_vk.commands[i]));
            }
        }
        for (size_t i = 0; i < MAX_FENCES; i++) {
            if (g_vk.fences[i].handle > 0) {
                g_vk.dev_api.destroy_fence(g_vk.device, g_vk.fences[i].fence, NULL);
                memset(&g_vk.fences[i], 0, sizeof(g_vk.fences[i]));
            }
        }
        for (size_t i = 0; i < MAX_SEMAPHORES; i++) {
            if (g_vk.semaphores[i].handle > 0) {
                if (g_vk.dev_api.destroy_semaphore && g_vk.semaphores[i].semaphore != VK_NULL_HANDLE) {
                    g_vk.dev_api.destroy_semaphore(g_vk.device, g_vk.semaphores[i].semaphore, NULL);
                }
                memset(&g_vk.semaphores[i], 0, sizeof(g_vk.semaphores[i]));
            }
        }
        for (size_t i = 0; i < MAX_QUERY_POOLS; i++) {
            if (g_vk.query_pools[i].handle > 0) {
                if (g_vk.dev_api.destroy_query_pool && g_vk.query_pools[i].pool != VK_NULL_HANDLE) {
                    g_vk.dev_api.destroy_query_pool(g_vk.device, g_vk.query_pools[i].pool, NULL);
                }
                memset(&g_vk.query_pools[i], 0, sizeof(g_vk.query_pools[i]));
            }
        }
        for (size_t i = 0; i < MAX_DESC_SETS; i++) {
            if (g_vk.desc_sets[i].handle > 0) {
                g_vk.dev_api.destroy_descriptor_pool(g_vk.device, g_vk.desc_sets[i].pool, NULL);
                g_vk.dev_api.destroy_descriptor_set_layout(g_vk.device, g_vk.desc_sets[i].layout, NULL);
                memset(&g_vk.desc_sets[i], 0, sizeof(g_vk.desc_sets[i]));
            }
        }
        for (size_t i = 0; i < MAX_PIPELINES; i++) {
            if (g_vk.pipelines[i].handle > 0) {
                g_vk.dev_api.destroy_pipeline(g_vk.device, g_vk.pipelines[i].pipeline, NULL);
                g_vk.dev_api.destroy_pipeline_layout(g_vk.device, g_vk.pipelines[i].pipe_layout, NULL);
                g_vk.dev_api.destroy_descriptor_set_layout(g_vk.device, g_vk.pipelines[i].desc_layout, NULL);
                memset(&g_vk.pipelines[i], 0, sizeof(g_vk.pipelines[i]));
            }
        }
        for (size_t i = 0; i < MAX_SHADERS; i++) {
            if (g_vk.shaders[i].handle > 0) {
                g_vk.dev_api.destroy_shader_module(g_vk.device, g_vk.shaders[i].module, NULL);
                memset(&g_vk.shaders[i], 0, sizeof(g_vk.shaders[i]));
            }
        }
        for (size_t i = 0; i < MAX_BUFFERS; i++) {
            if (g_vk.buffers[i].handle > 0) {
                if (g_vk.buffers[i].mapped) g_vk.dev_api.unmap_memory(g_vk.device, g_vk.buffers[i].memory);
                g_vk.dev_api.destroy_buffer(g_vk.device, g_vk.buffers[i].buffer, NULL);
                g_vk.dev_api.free_memory(g_vk.device, g_vk.buffers[i].memory, NULL);
                memset(&g_vk.buffers[i], 0, sizeof(g_vk.buffers[i]));
            }
        }
        destroy_current_device_locked();
    }
    if (g_vk.instance) {
        if (g_vk.loader.destroy_instance) g_vk.loader.destroy_instance(g_vk.instance, NULL);
        g_vk.instance = NULL;
    }
    g_vk.physical_device_count = 0;
    g_vk.retired_fence_count = 0;
    g_vk.last_error[0] = '\0';
    g_vk.selected_identity_v1[0] = '\0';
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_select_device(int64_t id) {
    lock_state();
    if (g_vk.async_compute_session_active) {
        set_last_error_locked("select_device: async compute session is still active");
        unlock_state();
        return 0;
    }
    if (g_vk.device_generation_quarantined) {
        set_last_error_locked("Cannot select a Vulkan device while device resources are live");
        unlock_state();
        return 0;
    }
    if (!ensure_instance_and_devices_locked()) {
        unlock_state();
        return 0;
    }
    if (id < 0 || (uint64_t)id >= g_vk.physical_device_count) {
        set_last_error_locked("Device index out of range");
        unlock_state();
        return 0;
    }
    uint32_t idx = (uint32_t)id;
    if (g_vk.device && g_vk.selected_device_idx == idx) {
        unlock_state();
        return 1;
    }
    if (has_live_device_resources_locked()) {
        set_last_error_locked("Cannot select a Vulkan device while device resources are live");
        unlock_state();
        return 0;
    }
    destroy_current_device_locked();
    int ok = create_device_for_index_locked(idx);
    unlock_state();
    return ok ? 1 : 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_get_device(void) {
    lock_state();
    int64_t tok = (g_vk.device && !g_vk.device_generation_quarantined) ? g_vk.selected_device_token : 0;
    unlock_state();
    return tok;
}

SPL_VK_EXPORT int64_t rt_vulkan_selected_device_index(void) {
    lock_state();
    int64_t idx = (!g_vk.device || g_vk.device_generation_quarantined) ? -1 : (int64_t)g_vk.selected_device_idx;
    unlock_state();
    return idx;
}

SPL_VK_EXPORT const char *rt_vulkan_device_name(int64_t id) {
    static char buf[256];
    lock_state();
    if (ensure_instance_and_devices_locked() && id >= 0 && (uint64_t)id < g_vk.physical_device_count) {
        snprintf(buf, sizeof(buf), "%s", g_vk.physical_devices[id].props.deviceName);
        unlock_state();
        return buf;
    }
    unlock_state();
    return "";
}

SPL_VK_EXPORT const char *rt_vulkan_selected_device_name(void) {
    static char buf[256];
    lock_state();
    if (g_vk.device && g_vk.selected_device_idx < g_vk.physical_device_count) {
        snprintf(buf, sizeof(buf), "%s", g_vk.physical_devices[g_vk.selected_device_idx].props.deviceName);
        unlock_state();
        return buf;
    }
    unlock_state();
    return "";
}

SPL_VK_EXPORT const char *rt_vulkan_device_type(int64_t id) {
    lock_state();
    if (ensure_instance_and_devices_locked() && id >= 0 && (uint64_t)id < g_vk.physical_device_count) {
        const char *t = device_type_to_str(g_vk.physical_devices[id].props.deviceType);
        unlock_state();
        return t;
    }
    unlock_state();
    return "";
}

SPL_VK_EXPORT const char *rt_vulkan_selected_device_type(void) {
    lock_state();
    if (g_vk.device && g_vk.selected_device_idx < g_vk.physical_device_count) {
        const char *t = device_type_to_str(g_vk.physical_devices[g_vk.selected_device_idx].props.deviceType);
        unlock_state();
        return t;
    }
    unlock_state();
    return "";
}

SPL_VK_EXPORT const char *rt_vulkan_device_driver_identity(int64_t id) {
    static char buf[512];
    lock_state();
    if (ensure_instance_and_devices_locked() && id >= 0 && (uint64_t)id < g_vk.physical_device_count) {
        snprintf(buf, sizeof(buf), "%s", g_vk.physical_devices[id].driver_identity);
        unlock_state();
        return buf;
    }
    unlock_state();
    return "";
}

SPL_VK_EXPORT const char *rt_vulkan_selected_device_driver_identity(void) {
    static char buf[512];
    lock_state();
    if (g_vk.device && g_vk.selected_device_idx < g_vk.physical_device_count) {
        snprintf(buf, sizeof(buf), "%s", g_vk.physical_devices[g_vk.selected_device_idx].driver_identity);
        unlock_state();
        return buf;
    }
    unlock_state();
    return "";
}

SPL_VK_EXPORT int64_t rt_vulkan_selected_device_driver_identity_hash(void) {
    lock_state();
    if (!g_vk.device || g_vk.selected_device_idx >= g_vk.physical_device_count) {
        unlock_state();
        return 0;
    }
    int64_t h = driver_identity_hash_str(g_vk.physical_devices[g_vk.selected_device_idx].driver_identity);
    unlock_state();
    return h;
}

SPL_VK_EXPORT int64_t rt_vulkan_device_memory(int64_t id) {
    lock_state();
    int64_t mem = 0;
    if (ensure_instance_and_devices_locked() && id >= 0 && (uint64_t)id < g_vk.physical_device_count)
        mem = g_vk.physical_devices[id].total_device_local_memory;
    unlock_state();
    return mem;
}

SPL_VK_EXPORT uint32_t rt_vulkan_device_api_version_raw(int64_t id) {
    lock_state();
    uint32_t ver = 0;
    if (ensure_instance_and_devices_locked() && id >= 0 && (uint64_t)id < g_vk.physical_device_count)
        ver = g_vk.physical_devices[id].props.apiVersion;
    unlock_state();
    return ver;
}

/* ============================================================================
 * Selected Physical Device v1 Queries
 * ============================================================================ */

SPL_VK_EXPORT const char *rt_vulkan_selected_device_identity_v1(int64_t expected_token) {
    lock_state();
    const PhysicalDeviceRecord *rec = selected_physical_owner_locked(expected_token);
    if (!rec || !g_vk.loader.get_physical_device_properties2) {
        unlock_state();
        return "";
    }
    VkPhysicalDeviceIDProperties id_props;
    VkPhysicalDeviceProperties2 p2;
    memset(&id_props, 0, sizeof(id_props));
    memset(&p2, 0, sizeof(p2));
    id_props.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_ID_PROPERTIES;
    p2.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2;
    p2.pNext = &id_props;
    g_vk.loader.get_physical_device_properties2(rec->handle, &p2);

    int dev_nz = 0, drv_nz = 0;
    for (int i = 0; i < 16; i++) {
        if (id_props.deviceUUID[i] != 0) dev_nz = 1;
        if (id_props.driverUUID[i] != 0) drv_nz = 1;
    }
    if (!dev_nz || !drv_nz) {
        unlock_state();
        return "";
    }
    char *dst = g_vk.selected_identity_v1;
    memcpy(dst, "v1:", 3);
    dst += 3;
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        *dst++ = hex[id_props.deviceUUID[i] >> 4];
        *dst++ = hex[id_props.deviceUUID[i] & 0xF];
    }
    *dst++ = ':';
    for (int i = 0; i < 16; i++) {
        *dst++ = hex[id_props.driverUUID[i] >> 4];
        *dst++ = hex[id_props.driverUUID[i] & 0xF];
    }
    *dst = '\0';
    unlock_state();
    return g_vk.selected_identity_v1;
}

static int64_t pack_core_api_versions(uint32_t app_api, uint32_t phys_api) {
    const uint32_t VARIANT_MASK = 0xE0000000u;
    const uint32_t PATCH_MASK = 0x00000FFFu;
    if ((app_api & VARIANT_MASK) != 0 || (phys_api & VARIANT_MASK) != 0 ||
        app_api < VK_API_VERSION_1_0 || phys_api < VK_API_VERSION_1_0) {
        return 0;
    }
    uint32_t usable = (app_api < phys_api ? app_api : phys_api) & ~PATCH_MASK;
    return (int64_t)(((uint64_t)phys_api << 32) | (uint64_t)usable);
}

SPL_VK_EXPORT int64_t rt_vulkan_selected_device_core_api_versions_v1(int64_t expected_token) {
    lock_state();
    const PhysicalDeviceRecord *rec = selected_physical_owner_locked(expected_token);
    if (!rec) {
        unlock_state();
        return 0;
    }
    int64_t packed = pack_core_api_versions(g_vk.instance_api_version, rec->props.apiVersion);
    unlock_state();
    return packed;
}

SPL_VK_EXPORT int64_t rt_vulkan_selected_device_compute_queue_v1(int64_t expected_token) {
    lock_state();
    const PhysicalDeviceRecord *rec = selected_physical_owner_locked(expected_token);
    if (!rec || !rec->has_compute || rec->compute_queue_count == 0) {
        unlock_state();
        return 0;
    }
    int64_t encoded = (int64_t)rec->compute_family_index + 1;
    unlock_state();
    return encoded;
}

SPL_VK_EXPORT int64_t rt_vulkan_selected_device_compute_limits_v1(int64_t expected_token, int64_t selector) {
    lock_state();
    const PhysicalDeviceRecord *rec = selected_physical_owner_locked(expected_token);
    if (!rec) {
        unlock_state();
        return 0;
    }
    const VkPhysicalDeviceLimits *lim = &rec->props.limits;
    uint32_t low = 0, high = 0;
    int valid = 1;
    switch (selector) {
    case 0: low = lim->maxComputeWorkGroupInvocations; high = lim->maxPushConstantsSize; break;
    case 1: low = lim->maxComputeWorkGroupSize[0]; high = lim->maxComputeWorkGroupSize[1]; break;
    case 2: low = lim->maxComputeWorkGroupSize[2]; high = lim->maxComputeWorkGroupCount[0]; break;
    case 3: low = lim->maxComputeWorkGroupCount[1]; high = lim->maxComputeWorkGroupCount[2]; break;
    case 4: low = lim->maxComputeSharedMemorySize; high = lim->maxStorageBufferRange; break;
    default: valid = 0; break;
    }
    unlock_state();
    return valid ? (int64_t)(((uint64_t)high << 32) | (uint64_t)low) : 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_selected_device_resource_bounds_v1(int64_t expected_token, int64_t selector) {
    lock_state();
    const PhysicalDeviceRecord *rec = selected_physical_owner_locked(expected_token);
    if (!rec) {
        unlock_state();
        return 0;
    }
    int64_t out = 0;
    if (selector == 0) {
        out = (int64_t)rec->queue_family_count;
    } else if (selector == 1) {
        uint32_t usable = (uint32_t)(pack_core_api_versions(g_vk.instance_api_version, rec->props.apiVersion) & 0xFFFFFFFFu);
        if (usable >= VK_API_VERSION_1_1 && g_vk.loader.get_physical_device_properties2) {
            VkPhysicalDeviceMaintenance3Properties m3;
            VkPhysicalDeviceProperties2 p2;
            memset(&m3, 0, sizeof(m3));
            memset(&p2, 0, sizeof(p2));
            m3.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MAINTENANCE_3_PROPERTIES;
            p2.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2;
            p2.pNext = &m3;
            g_vk.loader.get_physical_device_properties2(rec->handle, &p2);
            out = m3.maxMemoryAllocationSize <= (uint64_t)INT64_MAX ? (int64_t)m3.maxMemoryAllocationSize : INT64_MAX;
        }
    } else if (selector == 2) {
        if (g_vk.has_maintenance4_max_buffer_size) {
            out = g_vk.maintenance4_max_buffer_size <= (uint64_t)INT64_MAX ? (int64_t)g_vk.maintenance4_max_buffer_size : INT64_MAX;
        }
    }
    unlock_state();
    return out;
}

SPL_VK_EXPORT int64_t rt_vulkan_selected_device_fp32_controls_v1(int64_t expected_token) {
    lock_state();
    const PhysicalDeviceRecord *rec = selected_physical_owner_locked(expected_token);
    if (!rec || g_vk.instance_api_version < VK_API_VERSION_1_2 ||
        rec->props.apiVersion < VK_API_VERSION_1_2 || !g_vk.loader.get_physical_device_properties2) {
        unlock_state();
        return 0;
    }
    VkPhysicalDeviceFloatControlsProperties fc;
    VkPhysicalDeviceProperties2 p2;
    memset(&fc, 0, sizeof(fc));
    memset(&p2, 0, sizeof(p2));
    fc.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FLOAT_CONTROLS_PROPERTIES;
    p2.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2;
    p2.pNext = &fc;
    g_vk.loader.get_physical_device_properties2(rec->handle, &p2);
    int64_t bits = (fc.shaderRoundingModeRTEFloat32 == VK_TRUE ? 1 : 0) |
                   ((fc.shaderSignedZeroInfNanPreserveFloat32 == VK_TRUE ? 1 : 0) << 1);
    unlock_state();
    return bits;
}

static int64_t device_uuid_identity_locked(void) {
    if (!g_vk.device || g_vk.device_generation_quarantined ||
        g_vk.selected_device_idx >= g_vk.physical_device_count ||
        !g_vk.loader.get_physical_device_properties2) {
        return 0;
    }
    const PhysicalDeviceRecord *rec = &g_vk.physical_devices[g_vk.selected_device_idx];
    if (rec->props.apiVersion < VK_API_VERSION_1_1) {
        return 0;
    }
    VkPhysicalDeviceIDProperties id_props;
    VkPhysicalDeviceProperties2 p2;
    memset(&id_props, 0, sizeof(id_props));
    memset(&p2, 0, sizeof(p2));
    id_props.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_ID_PROPERTIES;
    p2.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2;
    p2.pNext = &id_props;
    g_vk.loader.get_physical_device_properties2(rec->handle, &p2);

    int nonzero = 0;
    for (int i = 0; i < 16; i++) {
        if (id_props.deviceUUID[i] != 0) {
            nonzero = 1;
            break;
        }
    }
    if (!nonzero) return 0;

    uint64_t hash = UINT64_C(14695981039346656037);
    for (int i = 0; i < 16; i++) {
        hash ^= (uint64_t)id_props.deviceUUID[i];
        hash *= UINT64_C(1099511628211);
    }
    uint64_t identity = hash & ((uint64_t)INT64_MAX >> 3);
    return identity == 0 ? 1 : (int64_t)identity;
}

SPL_VK_EXPORT int64_t rt_vulkan_device_uuid_identity(void) {
    lock_state();
    int64_t id = device_uuid_identity_locked();
    unlock_state();
    return id;
}

SPL_VK_EXPORT int64_t rt_vulkan_supports_external_interop(void) {
#ifdef _WIN32
    return 0;
#else
    lock_state();
    int ok = (g_vk.loader_ok && g_vk.device && !g_vk.device_generation_quarantined &&
              g_vk.supports_external_memory_fd && g_vk.supports_external_semaphore_fd &&
              device_uuid_identity_locked() != 0) ? 1 : 0;
    unlock_state();
    return ok ? 1 : 0;
#endif
}

SPL_VK_EXPORT const char *rt_vulkan_get_last_error(void) {
    static char buf[512];
    lock_state();
    snprintf(buf, sizeof(buf), "%s", g_vk.last_error);
    unlock_state();
    return buf;
}

/* ============================================================================
 * Buffer Allocation & Transfers (Persistently Mapped HOST_COHERENT)
 * ============================================================================ */

static int try_alloc_memory_with_flags_pnext(
    const VkPhysicalDeviceMemoryProperties *mp,
    uint32_t type_bits,
    VkFlags required_flags,
    uint64_t alloc_size,
    const void *pnext,
    VkDeviceMemory *out_mem
) {
    for (uint32_t i = 0; i < mp->memoryTypeCount && i < 32; i++) {
        if (!(type_bits & (1u << i))) continue;
        if ((mp->memoryTypes[i].propertyFlags & required_flags) != required_flags) continue;
        VkMemoryAllocateInfo mai;
        memset(&mai, 0, sizeof(mai));
        mai.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO;
        mai.pNext = pnext;
        mai.allocationSize = alloc_size;
        mai.memoryTypeIndex = i;
        if (g_vk.dev_api.allocate_memory(g_vk.device, &mai, NULL, out_mem) == VK_SUCCESS) {
            return 1;
        }
    }
    return 0;
}

static int try_alloc_memory_with_flags(
    const VkPhysicalDeviceMemoryProperties *mp,
    uint32_t type_bits,
    VkFlags required_flags,
    uint64_t alloc_size,
    VkDeviceMemory *out_mem
) {
    return try_alloc_memory_with_flags_pnext(mp, type_bits, required_flags, alloc_size, NULL, out_mem);
}

SPL_VK_EXPORT int64_t rt_vulkan_alloc_buffer(int64_t size, int64_t usage) {
    if (size <= 0 || size > MAX_RAW_TRANSFER_BYTES) return 0;
    lock_state();
    if (!g_vk.device || g_vk.device_generation_quarantined) {
        set_last_error_locked("alloc_buffer: Vulkan device not initialised");
        unlock_state();
        return 0;
    }
    size_t slot = MAX_BUFFERS;
    for (size_t i = 0; i < MAX_BUFFERS; i++) {
        if (g_vk.buffers[i].handle == 0) { slot = i; break; }
    }
    if (slot == MAX_BUFFERS) {
        set_last_error_locked("alloc_buffer: buffer table full");
        unlock_state();
        return 0;
    }

    VkFlags vk_usage = VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT;
    if (usage & 0x80) vk_usage |= VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
    if (usage & 0x10) vk_usage |= VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT;
    if (usage & 0x40) vk_usage |= VK_BUFFER_USAGE_VERTEX_BUFFER_BIT;
    if (usage & 0x20) vk_usage |= VK_BUFFER_USAGE_INDEX_BUFFER_BIT;
    if ((usage & 0xF0) == 0) vk_usage |= VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;

    VkBufferCreateInfo bci;
    memset(&bci, 0, sizeof(bci));
    bci.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO;
    bci.size = (uint64_t)size;
    bci.usage = vk_usage;
    bci.sharingMode = VK_SHARING_MODE_EXCLUSIVE;

    VkBuffer buf = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_buffer(g_vk.device, &bci, NULL, &buf) != VK_SUCCESS || buf == VK_NULL_HANDLE) {
        set_last_error_locked("alloc_buffer: vkCreateBuffer failed");
        unlock_state();
        return 0;
    }

    VkMemoryRequirements req;
    memset(&req, 0, sizeof(req));
    g_vk.dev_api.get_buffer_memory_requirements(g_vk.device, buf, &req);

    const VkPhysicalDeviceMemoryProperties *mp = &g_vk.physical_devices[g_vk.selected_device_idx].mem_props;
    VkDeviceMemory mem = VK_NULL_HANDLE;
    if (!try_alloc_memory_with_flags(mp, req.memoryTypeBits,
            VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT | VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT,
            req.size, &mem)) {
        if (!try_alloc_memory_with_flags(mp, req.memoryTypeBits,
                VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT,
                req.size, &mem)) {
            g_vk.dev_api.destroy_buffer(g_vk.device, buf, NULL);
            set_last_error_locked("alloc_buffer: no suitable HOST_VISIBLE|HOST_COHERENT memory");
            unlock_state();
            return 0;
        }
    }

    if (g_vk.dev_api.bind_buffer_memory(g_vk.device, buf, mem, 0) != VK_SUCCESS) {
        g_vk.dev_api.free_memory(g_vk.device, mem, NULL);
        g_vk.dev_api.destroy_buffer(g_vk.device, buf, NULL);
        set_last_error_locked("alloc_buffer: vkBindBufferMemory failed");
        unlock_state();
        return 0;
    }

    void *mapped = NULL;
    if (g_vk.dev_api.map_memory(g_vk.device, mem, 0, req.size, 0, &mapped) != VK_SUCCESS || !mapped) {
        g_vk.dev_api.free_memory(g_vk.device, mem, NULL);
        g_vk.dev_api.destroy_buffer(g_vk.device, buf, NULL);
        set_last_error_locked("alloc_buffer: vkMapMemory failed");
        unlock_state();
        return 0;
    }

    int64_t h = alloc_handle_locked();
    if (h <= 0) {
        g_vk.dev_api.unmap_memory(g_vk.device, mem);
        g_vk.dev_api.free_memory(g_vk.device, mem, NULL);
        g_vk.dev_api.destroy_buffer(g_vk.device, buf, NULL);
        unlock_state();
        return 0;
    }

    g_vk.buffers[slot].handle = h;
    g_vk.buffers[slot].buffer = buf;
    g_vk.buffers[slot].memory = mem;
    g_vk.buffers[slot].size = (uint64_t)size;
    g_vk.buffers[slot].mapped = mapped;
    g_vk.buffers[slot].ref_count = 0;
    g_vk.buffers[slot].retired = 0;
    g_vk.buffers[slot].is_external = 0;
    unlock_state();
    return h;
}

SPL_VK_EXPORT int64_t rt_vulkan_alloc_external_buffer(int64_t size, int64_t usage) {
#ifdef _WIN32
    (void)size; (void)usage;
    return 0;
#else
    if (size <= 0 || size > MAX_RAW_TRANSFER_BYTES) return 0;
    lock_state();
    if (!g_vk.device || g_vk.device_generation_quarantined) {
        set_last_error_locked("alloc_external_buffer: Vulkan device not initialised");
        unlock_state();
        return 0;
    }
    if (!g_vk.supports_external_memory_fd || !g_vk.dev_api.get_memory_fd_khr) {
        set_last_error_locked("alloc_external_buffer: VK_KHR_external_memory_fd is not supported on this device");
        unlock_state();
        return 0;
    }
    size_t slot = MAX_BUFFERS;
    for (size_t i = 0; i < MAX_BUFFERS; i++) {
        if (g_vk.buffers[i].handle == 0) { slot = i; break; }
    }
    if (slot == MAX_BUFFERS) {
        set_last_error_locked("alloc_external_buffer: buffer table full");
        unlock_state();
        return 0;
    }

    VkFlags vk_usage = VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT;
    if (usage & 0x80) vk_usage |= VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
    if (usage & 0x10) vk_usage |= VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT;
    if (usage & 0x40) vk_usage |= VK_BUFFER_USAGE_VERTEX_BUFFER_BIT;
    if (usage & 0x20) vk_usage |= VK_BUFFER_USAGE_INDEX_BUFFER_BIT;
    if ((usage & 0xF0) == 0) vk_usage |= VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;

    VkExternalMemoryBufferCreateInfo ext_buf_info;
    memset(&ext_buf_info, 0, sizeof(ext_buf_info));
    ext_buf_info.sType = VK_STRUCTURE_TYPE_EXTERNAL_MEMORY_BUFFER_CREATE_INFO;
    ext_buf_info.handleTypes = VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD_BIT;

    VkBufferCreateInfo bci;
    memset(&bci, 0, sizeof(bci));
    bci.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO;
    bci.pNext = &ext_buf_info;
    bci.size = (uint64_t)size;
    bci.usage = vk_usage;
    bci.sharingMode = VK_SHARING_MODE_EXCLUSIVE;

    VkBuffer buf = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_buffer(g_vk.device, &bci, NULL, &buf) != VK_SUCCESS || buf == VK_NULL_HANDLE) {
        set_last_error_locked("alloc_external_buffer: vkCreateBuffer failed");
        unlock_state();
        return 0;
    }

    VkMemoryRequirements req;
    memset(&req, 0, sizeof(req));
    g_vk.dev_api.get_buffer_memory_requirements(g_vk.device, buf, &req);

    VkMemoryDedicatedAllocateInfo dedicated;
    memset(&dedicated, 0, sizeof(dedicated));
    dedicated.sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO;
    dedicated.buffer = buf;

    VkExportMemoryAllocateInfo export_info;
    memset(&export_info, 0, sizeof(export_info));
    export_info.sType = VK_STRUCTURE_TYPE_EXPORT_MEMORY_ALLOCATE_INFO;
    export_info.pNext = &dedicated;
    export_info.handleTypes = VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD_BIT;

    const VkPhysicalDeviceMemoryProperties *mp = &g_vk.physical_devices[g_vk.selected_device_idx].mem_props;
    VkDeviceMemory mem = VK_NULL_HANDLE;
    if (!try_alloc_memory_with_flags_pnext(mp, req.memoryTypeBits,
            VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, req.size, &export_info, &mem)) {
        if (!try_alloc_memory_with_flags_pnext(mp, req.memoryTypeBits,
                0u, req.size, &export_info, &mem)) {
            g_vk.dev_api.destroy_buffer(g_vk.device, buf, NULL);
            set_last_error_locked("alloc_external_buffer: no compatible memory type for external buffer");
            unlock_state();
            return 0;
        }
    }

    if (g_vk.dev_api.bind_buffer_memory(g_vk.device, buf, mem, 0) != VK_SUCCESS) {
        g_vk.dev_api.free_memory(g_vk.device, mem, NULL);
        g_vk.dev_api.destroy_buffer(g_vk.device, buf, NULL);
        set_last_error_locked("alloc_external_buffer: vkBindBufferMemory failed");
        unlock_state();
        return 0;
    }

    int64_t h = alloc_handle_locked();
    if (h <= 0) {
        g_vk.dev_api.free_memory(g_vk.device, mem, NULL);
        g_vk.dev_api.destroy_buffer(g_vk.device, buf, NULL);
        unlock_state();
        return 0;
    }

    g_vk.buffers[slot].handle = h;
    g_vk.buffers[slot].buffer = buf;
    g_vk.buffers[slot].memory = mem;
    g_vk.buffers[slot].size = (uint64_t)size;
    g_vk.buffers[slot].mapped = NULL;
    g_vk.buffers[slot].ref_count = 0;
    g_vk.buffers[slot].retired = 0;
    g_vk.buffers[slot].is_external = 1;
    unlock_state();
    return h;
#endif
}

SPL_VK_EXPORT int64_t rt_vulkan_export_buffer_fd(int64_t handle) {
#ifdef _WIN32
    (void)handle;
    return -1;
#else
    if (handle <= 0) return -1;
    lock_state();
    BufferEntry *b = find_buffer_locked(handle);
    if (!b || !b->is_external || !g_vk.device || !g_vk.supports_external_memory_fd || !g_vk.dev_api.get_memory_fd_khr) {
        set_last_error_locked("export_buffer_fd: invalid external buffer handle or VK_KHR_external_memory_fd unavailable");
        unlock_state();
        return -1;
    }
    VkMemoryGetFdInfoKHR info;
    memset(&info, 0, sizeof(info));
    info.sType = VK_STRUCTURE_TYPE_MEMORY_GET_FD_INFO_KHR;
    info.memory = b->memory;
    info.handleType = VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD_BIT;
    int fd = -1;
    VkResult res = g_vk.dev_api.get_memory_fd_khr(g_vk.device, &info, &fd);
    if (res != VK_SUCCESS || fd < 0) {
        set_last_error_locked("export_buffer_fd: vkGetMemoryFdKHR failed");
        unlock_state();
        return -1;
    }
    unlock_state();
    return (int64_t)fd;
#endif
}

SPL_VK_EXPORT int64_t rt_vulkan_free_buffer(int64_t handle) {
    if (handle <= 0) return 0;
    lock_state();
    BufferEntry *b = find_buffer_locked(handle);
    if (!b) {
        unlock_state();
        return 0;
    }
    if (g_vk.device) {
        if (b->mapped) g_vk.dev_api.unmap_memory(g_vk.device, b->memory);
        g_vk.dev_api.destroy_buffer(g_vk.device, b->buffer, NULL);
        g_vk.dev_api.free_memory(g_vk.device, b->memory, NULL);
    }
    memset(b, 0, sizeof(*b));
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_copy_to_buffer_raw(int64_t handle, int64_t data_ptr, int64_t byte_count, int64_t offset) {
    if (byte_count < 0 || offset < 0 || byte_count > MAX_RAW_TRANSFER_BYTES) return 0;
    if (offset > INT64_MAX - byte_count) return 0;
    int64_t end = offset + byte_count;
    lock_state();
    BufferEntry *b = find_buffer_locked(handle);
    if (!b || (uint64_t)end > b->size) {
        unlock_state();
        return 0;
    }
    if (byte_count == 0) {
        unlock_state();
        return 1;
    }
    if (data_ptr == 0 || !b->mapped) {
        unlock_state();
        return 0;
    }
    memcpy((uint8_t *)b->mapped + (size_t)offset, (const void *)(uintptr_t)data_ptr, (size_t)byte_count);
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_copy_from_buffer_raw(int64_t data_ptr, int64_t byte_count, int64_t handle, int64_t offset) {
    if (byte_count < 0 || offset < 0 || byte_count > MAX_RAW_TRANSFER_BYTES) return 0;
    if (offset > INT64_MAX - byte_count) return 0;
    int64_t end = offset + byte_count;
    lock_state();
    BufferEntry *b = find_buffer_locked(handle);
    if (!b || (uint64_t)end > b->size) {
        unlock_state();
        return 0;
    }
    if (byte_count == 0) {
        unlock_state();
        return 1;
    }
    if (data_ptr == 0 || !b->mapped) {
        unlock_state();
        return 0;
    }
    memcpy((void *)(uintptr_t)data_ptr, (const uint8_t *)b->mapped + (size_t)offset, (size_t)byte_count);
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_copy_from_buffer_strided_raw(
    int64_t data_ptr, int64_t data_len, int64_t handle,
    int64_t src_offset, int64_t row_bytes, int64_t row_count, int64_t src_stride
) {
    if (data_len < 0 || src_offset < 0 || row_bytes < 0 || row_count < 0 || src_stride < 0 ||
        (row_count > 0 && row_bytes > 0 && src_stride < row_bytes) ||
        data_len > MAX_RAW_TRANSFER_BYTES || row_count > 16384) {
        return 0;
    }
    if (row_count > 0 && row_bytes > INT64_MAX / row_count) return 0;
    if (row_bytes * row_count != data_len) return 0;
    if (data_len > 0 && data_ptr == 0) return 0;
    if (data_len == 0) return 1;
    if (row_count > 1 && src_stride > (INT64_MAX - src_offset) / (row_count - 1)) return 0;
    int64_t last_off = src_offset + src_stride * (row_count - 1);
    if (last_off > INT64_MAX - row_bytes) return 0;
    int64_t end = last_off + row_bytes;

    lock_state();
    BufferEntry *b = find_buffer_locked(handle);
    if (!b || !b->mapped || (uint64_t)end > b->size) {
        unlock_state();
        return 0;
    }
    uint8_t *dst = (uint8_t *)(uintptr_t)data_ptr;
    const uint8_t *src = (const uint8_t *)b->mapped + (size_t)src_offset;
    for (int64_t r = 0; r < row_count; r++) {
        memcpy(dst + (size_t)(r * row_bytes), src + (size_t)(r * src_stride), (size_t)row_bytes);
    }
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_copy_from_buffer_regions_raw(
    int64_t data_ptr, int64_t data_len, int64_t handle,
    int64_t regions_ptr, int64_t regions_len
) {
    if (data_len <= 0 || data_len > MAX_RAW_TRANSFER_BYTES || data_ptr == 0 ||
        regions_ptr == 0 || regions_len <= 0 || regions_len % 32 != 0 ||
        regions_len > 1024 * 32) {
        return 0;
    }
    size_t count = (size_t)(regions_len / 32);
    const uint8_t *raw = (const uint8_t *)(uintptr_t)regions_ptr;
    int64_t total_packed = 0;
    int64_t total_rows = 0;

    lock_state();
    BufferEntry *b = find_buffer_locked(handle);
    if (!b || !b->mapped) {
        unlock_state();
        return 0;
    }
    for (size_t i = 0; i < count; i++) {
        uint64_t src_off, rbytes, rcount, rstride;
        memcpy(&src_off, raw + i * 32 + 0, 8);
        memcpy(&rbytes,  raw + i * 32 + 8, 8);
        memcpy(&rcount,  raw + i * 32 + 16, 8);
        memcpy(&rstride, raw + i * 32 + 24, 8);
        if (rcount == 0 || rbytes == 0 || rstride < rbytes || rcount > 16384 - (uint64_t)total_rows) {
            unlock_state();
            return 0;
        }
        if (rbytes > (uint64_t)MAX_RAW_TRANSFER_BYTES / rcount) {
            unlock_state();
            return 0;
        }
        uint64_t reg_bytes = rbytes * rcount;
        if (reg_bytes > (uint64_t)(data_len - total_packed)) {
            unlock_state();
            return 0;
        }
        if (rstride > (UINT64_MAX - src_off) / (rcount > 1 ? rcount - 1 : 1)) {
            unlock_state();
            return 0;
        }
        uint64_t end = src_off + (rcount - 1) * rstride + rbytes;
        if (end > b->size) {
            unlock_state();
            return 0;
        }
        total_rows += (int64_t)rcount;
        total_packed += (int64_t)reg_bytes;
    }
    if (total_packed != data_len) {
        unlock_state();
        return 0;
    }
    uint8_t *dst = (uint8_t *)(uintptr_t)data_ptr;
    for (size_t i = 0; i < count; i++) {
        uint64_t src_off, rbytes, rcount, rstride;
        memcpy(&src_off, raw + i * 32 + 0, 8);
        memcpy(&rbytes,  raw + i * 32 + 8, 8);
        memcpy(&rcount,  raw + i * 32 + 16, 8);
        memcpy(&rstride, raw + i * 32 + 24, 8);
        const uint8_t *src = (const uint8_t *)b->mapped + (size_t)src_off;
        for (uint64_t r = 0; r < rcount; r++) {
            memcpy(dst, src + (size_t)(r * rstride), (size_t)rbytes);
            dst += (size_t)rbytes;
        }
    }
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_copy_buffer(int64_t dst, int64_t src, int64_t size) {
    if (size <= 0 || size > MAX_RAW_TRANSFER_BYTES) return 0;
    lock_state();
    BufferEntry *bd = find_buffer_locked(dst);
    BufferEntry *bs = find_buffer_locked(src);
    if (!bd || !bs || !bd->mapped || !bs->mapped ||
        (uint64_t)size > bd->size || (uint64_t)size > bs->size) {
        unlock_state();
        return 0;
    }
    if (g_vk.device && g_vk.dev_api.device_wait_idle) {
        g_vk.dev_api.device_wait_idle(g_vk.device);
    }
    memcpy(bd->mapped, bs->mapped, (size_t)size);
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_readback_u32_raw_checksum(
    int64_t data_ptr, int64_t pixel_count, int64_t handle, int64_t offset
) {
    if (pixel_count <= 0 || offset < 0 || pixel_count > MAX_RAW_TRANSFER_BYTES / 4) return -1;
    int64_t byte_count = pixel_count * 4;
    if (offset > INT64_MAX - byte_count) return -1;
    int64_t end = offset + byte_count;
    lock_state();
    BufferEntry *b = find_buffer_locked(handle);
    if (!b || !b->mapped || (uint64_t)end > b->size) {
        unlock_state();
        return -1;
    }
    const uint8_t *src = (const uint8_t *)b->mapped + (size_t)offset;
    const uint8_t *sum_src = src;
    if (data_ptr != 0) {
        memcpy((void *)(uintptr_t)data_ptr, src, (size_t)byte_count);
        sum_src = (const uint8_t *)(uintptr_t)data_ptr;
    }
    uint64_t sum = 0;
    for (int64_t i = 0; i < pixel_count; i++) {
        uint32_t px = 0;
        memcpy(&px, sum_src + (size_t)(i * 4), 4);
        sum += (uint64_t)px;
    }
    unlock_state();
    return (int64_t)(sum % UINT64_C(2147483647));
}

SPL_VK_EXPORT int64_t rt_vulkan_readback_u32_checksum_only(
    int64_t handle, int64_t pixel_count, int64_t offset
) {
    return rt_vulkan_readback_u32_raw_checksum(0, pixel_count, handle, offset);
}

/* ============================================================================
 * Shaders, Compute Pipelines, Descriptor Sets
 * ============================================================================ */

SPL_VK_EXPORT int64_t rt_vulkan_compile_spirv_raw(int64_t data_ptr, int64_t byte_count) {
    if (data_ptr == 0 || byte_count < 20 || byte_count > 64 * 1024 * 1024 || (byte_count % 4) != 0)
        return 0;

    size_t wc = (size_t)byte_count / 4;
    uint32_t *words = (uint32_t *)malloc((size_t)byte_count);
    if (!words) return 0;
    memcpy(words, (const void *)(uintptr_t)data_ptr, (size_t)byte_count);

    uint32_t binding_count = 1;
    if (!parse_spirv_storage_bindings(words, wc, &binding_count)) {
        free(words);
        lock_state();
        set_last_error_locked("compile_spirv: invalid SPIR-V header or descriptor bindings");
        unlock_state();
        return 0;
    }

    lock_state();
    if (!g_vk.device || g_vk.device_generation_quarantined) {
        free(words);
        set_last_error_locked("compile_spirv: Vulkan device not initialised");
        unlock_state();
        return 0;
    }
    size_t slot = MAX_SHADERS;
    for (size_t i = 0; i < MAX_SHADERS; i++) {
        if (g_vk.shaders[i].handle == 0) { slot = i; break; }
    }
    if (slot == MAX_SHADERS) {
        free(words);
        set_last_error_locked("compile_spirv: shader table full");
        unlock_state();
        return 0;
    }

    VkShaderModuleCreateInfo smci;
    memset(&smci, 0, sizeof(smci));
    smci.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO;
    smci.codeSize = (size_t)byte_count;
    smci.pCode = words;

    VkShaderModule mod = VK_NULL_HANDLE;
    VkResult res = g_vk.dev_api.create_shader_module(g_vk.device, &smci, NULL, &mod);
    free(words);
    if (res != VK_SUCCESS || mod == VK_NULL_HANDLE) {
        set_last_error_locked("compile_spirv: vkCreateShaderModule failed");
        unlock_state();
        return 0;
    }

    int64_t h = alloc_handle_locked();
    if (h <= 0) {
        g_vk.dev_api.destroy_shader_module(g_vk.device, mod, NULL);
        unlock_state();
        return 0;
    }
    g_vk.shaders[slot].handle = h;
    g_vk.shaders[slot].module = mod;
    g_vk.shaders[slot].binding_count = binding_count;
    unlock_state();
    return h;
}

SPL_VK_EXPORT int64_t rt_vulkan_compile_glsl(int64_t source_ptr) {
    (void)source_ptr;
    lock_state();
    set_last_error_locked("GLSL compilation not supported. Use pre-compiled SPIR-V via rt_vulkan_compile_spirv.");
    unlock_state();
    return 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_destroy_shader(int64_t module) {
    if (module <= 0) return 0;
    lock_state();
    ShaderEntry *s = find_shader_locked(module);
    if (!s) {
        unlock_state();
        return 0;
    }
    if (g_vk.device && s->module != VK_NULL_HANDLE) {
        g_vk.dev_api.destroy_shader_module(g_vk.device, s->module, NULL);
    }
    memset(s, 0, sizeof(*s));
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_create_compute_pipeline_raw(
    int64_t shader_module, int64_t entry_ptr, int64_t entry_len, int64_t push_constant_size
) {
    if (shader_module <= 0 || entry_ptr == 0 || entry_len <= 0 || entry_len > 4096)
        return 0;
    char entry_buf[4097];
    memcpy(entry_buf, (const void *)(uintptr_t)entry_ptr, (size_t)entry_len);
    entry_buf[(size_t)entry_len] = '\0';
    if (strlen(entry_buf) != (size_t)entry_len) return 0;

    lock_state();
    if (!g_vk.device || g_vk.device_generation_quarantined ||
        g_vk.selected_device_idx >= g_vk.physical_device_count) {
        set_last_error_locked("create_compute_pipeline: Vulkan device not initialised");
        unlock_state();
        return 0;
    }
    uint32_t max_push = g_vk.physical_devices[g_vk.selected_device_idx].props.limits.maxPushConstantsSize;
    if (push_constant_size < 0 || (uint64_t)push_constant_size > (uint64_t)max_push || (push_constant_size % 4) != 0) {
        set_last_error_locked("create_compute_pipeline: invalid push constant size");
        unlock_state();
        return 0;
    }
    ShaderEntry *s = find_shader_locked(shader_module);
    if (!s) {
        set_last_error_locked("create_compute_pipeline: unknown shader handle");
        unlock_state();
        return 0;
    }
    size_t slot = MAX_PIPELINES;
    for (size_t i = 0; i < MAX_PIPELINES; i++) {
        if (g_vk.pipelines[i].handle == 0) { slot = i; break; }
    }
    if (slot == MAX_PIPELINES) {
        set_last_error_locked("create_compute_pipeline: pipeline table full");
        unlock_state();
        return 0;
    }

    uint32_t bcount = s->binding_count > 0 ? s->binding_count : 1;
    if (bcount > MAX_SHADER_BINDINGS) bcount = MAX_SHADER_BINDINGS;

    VkDescriptorSetLayoutBinding bindings[MAX_SHADER_BINDINGS];
    memset(bindings, 0, sizeof(bindings));
    for (uint32_t i = 0; i < bcount; i++) {
        bindings[i].binding = i;
        bindings[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        bindings[i].descriptorCount = 1;
        bindings[i].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
    }

    VkDescriptorSetLayoutCreateInfo dsl_ci;
    memset(&dsl_ci, 0, sizeof(dsl_ci));
    dsl_ci.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO;
    dsl_ci.bindingCount = bcount;
    dsl_ci.pBindings = bindings;

    VkDescriptorSetLayout dsl = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_descriptor_set_layout(g_vk.device, &dsl_ci, NULL, &dsl) != VK_SUCCESS || dsl == VK_NULL_HANDLE) {
        set_last_error_locked("create_compute_pipeline: vkCreateDescriptorSetLayout failed");
        unlock_state();
        return 0;
    }

    VkPushConstantRange pcr;
    memset(&pcr, 0, sizeof(pcr));
    pcr.stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
    pcr.offset = 0;
    pcr.size = (uint32_t)push_constant_size;

    VkPipelineLayoutCreateInfo pl_ci;
    memset(&pl_ci, 0, sizeof(pl_ci));
    pl_ci.sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO;
    pl_ci.setLayoutCount = 1;
    pl_ci.pSetLayouts = &dsl;
    pl_ci.pushConstantRangeCount = push_constant_size > 0 ? 1u : 0u;
    pl_ci.pPushConstantRanges = push_constant_size > 0 ? &pcr : NULL;

    VkPipelineLayout pl = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_pipeline_layout(g_vk.device, &pl_ci, NULL, &pl) != VK_SUCCESS || pl == VK_NULL_HANDLE) {
        g_vk.dev_api.destroy_descriptor_set_layout(g_vk.device, dsl, NULL);
        set_last_error_locked("create_compute_pipeline: vkCreatePipelineLayout failed");
        unlock_state();
        return 0;
    }

    VkComputePipelineCreateInfo cp_ci;
    memset(&cp_ci, 0, sizeof(cp_ci));
    cp_ci.sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO;
    cp_ci.stage.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;
    cp_ci.stage.stage = VK_SHADER_STAGE_COMPUTE_BIT;
    cp_ci.stage.module = s->module;
    cp_ci.stage.pName = entry_buf;
    cp_ci.layout = pl;

    VkPipeline pipe = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_compute_pipelines(g_vk.device, VK_NULL_HANDLE, 1, &cp_ci, NULL, &pipe) != VK_SUCCESS || pipe == VK_NULL_HANDLE) {
        g_vk.dev_api.destroy_pipeline_layout(g_vk.device, pl, NULL);
        g_vk.dev_api.destroy_descriptor_set_layout(g_vk.device, dsl, NULL);
        set_last_error_locked("create_compute_pipeline: vkCreateComputePipelines failed");
        unlock_state();
        return 0;
    }

    int64_t h = alloc_handle_locked();
    if (h <= 0) {
        g_vk.dev_api.destroy_pipeline(g_vk.device, pipe, NULL);
        g_vk.dev_api.destroy_pipeline_layout(g_vk.device, pl, NULL);
        g_vk.dev_api.destroy_descriptor_set_layout(g_vk.device, dsl, NULL);
        unlock_state();
        return 0;
    }
    g_vk.pipelines[slot].handle = h;
    g_vk.pipelines[slot].pipeline = pipe;
    g_vk.pipelines[slot].pipe_layout = pl;
    g_vk.pipelines[slot].desc_layout = dsl;
    g_vk.pipelines[slot].binding_count = bcount;
    g_vk.pipelines[slot].push_constant_size = (uint32_t)push_constant_size;
    unlock_state();
    return h;
}

SPL_VK_EXPORT int64_t rt_vulkan_destroy_pipeline(int64_t pipe) {
    if (pipe <= 0) return 0;
    lock_state();
    PipelineEntry *p = find_pipeline_locked(pipe);
    if (!p) {
        unlock_state();
        return 0;
    }
    if (g_vk.device) {
        g_vk.dev_api.destroy_pipeline(g_vk.device, p->pipeline, NULL);
        g_vk.dev_api.destroy_pipeline_layout(g_vk.device, p->pipe_layout, NULL);
        g_vk.dev_api.destroy_descriptor_set_layout(g_vk.device, p->desc_layout, NULL);
    }
    memset(p, 0, sizeof(*p));
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_create_descriptor_set(int64_t pipe) {
    lock_state();
    if (!g_vk.device || g_vk.device_generation_quarantined) {
        set_last_error_locked("create_descriptor_set: Vulkan device not initialised");
        unlock_state();
        return 0;
    }
    size_t slot = MAX_DESC_SETS;
    for (size_t i = 0; i < MAX_DESC_SETS; i++) {
        if (g_vk.desc_sets[i].handle == 0) { slot = i; break; }
    }
    if (slot == MAX_DESC_SETS) {
        set_last_error_locked("create_descriptor_set: descriptor table full");
        unlock_state();
        return 0;
    }
    PipelineEntry *p = find_pipeline_locked(pipe);
    uint32_t bcount = (p && p->binding_count > 0) ? p->binding_count : 1;
    if (bcount > MAX_SHADER_BINDINGS) bcount = MAX_SHADER_BINDINGS;

    VkDescriptorSetLayoutBinding bindings[MAX_SHADER_BINDINGS];
    memset(bindings, 0, sizeof(bindings));
    for (uint32_t i = 0; i < bcount; i++) {
        bindings[i].binding = i;
        bindings[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        bindings[i].descriptorCount = 1;
        bindings[i].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
    }
    VkDescriptorSetLayoutCreateInfo dsl_ci;
    memset(&dsl_ci, 0, sizeof(dsl_ci));
    dsl_ci.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO;
    dsl_ci.bindingCount = bcount;
    dsl_ci.pBindings = bindings;

    VkDescriptorSetLayout dsl = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_descriptor_set_layout(g_vk.device, &dsl_ci, NULL, &dsl) != VK_SUCCESS || dsl == VK_NULL_HANDLE) {
        set_last_error_locked("create_descriptor_set: vkCreateDescriptorSetLayout failed");
        unlock_state();
        return 0;
    }

    VkDescriptorPoolSize dps;
    dps.type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    dps.descriptorCount = 16u * bcount;

    VkDescriptorPoolCreateInfo dp_ci;
    memset(&dp_ci, 0, sizeof(dp_ci));
    dp_ci.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO;
    dp_ci.flags = VK_DESCRIPTOR_POOL_CREATE_FREE_DESCRIPTOR_SET_BIT;
    dp_ci.maxSets = 16;
    dp_ci.poolSizeCount = 1;
    dp_ci.pPoolSizes = &dps;

    VkDescriptorPool pool = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_descriptor_pool(g_vk.device, &dp_ci, NULL, &pool) != VK_SUCCESS || pool == VK_NULL_HANDLE) {
        g_vk.dev_api.destroy_descriptor_set_layout(g_vk.device, dsl, NULL);
        set_last_error_locked("create_descriptor_set: vkCreateDescriptorPool failed");
        unlock_state();
        return 0;
    }

    VkDescriptorSetAllocateInfo ds_ai;
    memset(&ds_ai, 0, sizeof(ds_ai));
    ds_ai.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO;
    ds_ai.descriptorPool = pool;
    ds_ai.descriptorSetCount = 1;
    ds_ai.pSetLayouts = &dsl;

    VkDescriptorSet set = VK_NULL_HANDLE;
    if (g_vk.dev_api.allocate_descriptor_sets(g_vk.device, &ds_ai, &set) != VK_SUCCESS || set == VK_NULL_HANDLE) {
        g_vk.dev_api.destroy_descriptor_pool(g_vk.device, pool, NULL);
        g_vk.dev_api.destroy_descriptor_set_layout(g_vk.device, dsl, NULL);
        set_last_error_locked("create_descriptor_set: vkAllocateDescriptorSets failed");
        unlock_state();
        return 0;
    }

    int64_t h = alloc_handle_locked();
    if (h <= 0) {
        g_vk.dev_api.destroy_descriptor_pool(g_vk.device, pool, NULL);
        g_vk.dev_api.destroy_descriptor_set_layout(g_vk.device, dsl, NULL);
        unlock_state();
        return 0;
    }

    g_vk.desc_sets[slot].handle = h;
    g_vk.desc_sets[slot].pool = pool;
    g_vk.desc_sets[slot].layout = dsl;
    g_vk.desc_sets[slot].set = set;
    g_vk.desc_sets[slot].binding_count = bcount;
    memset(g_vk.desc_sets[slot].bound_buffers, 0, sizeof(g_vk.desc_sets[slot].bound_buffers));
    unlock_state();
    return h;
}

SPL_VK_EXPORT int64_t rt_vulkan_bind_buffer(int64_t descriptor_set, int64_t binding, int64_t buf) {
    if (descriptor_set <= 0 || binding < 0 || binding >= MAX_SHADER_BINDINGS || buf <= 0) return 0;
    lock_state();
    if (!g_vk.device || g_vk.quarantined_count > 0) {
        set_last_error_locked("bind_buffer: prior completion is unknown");
        unlock_state();
        return 0;
    }
    DescSetEntry *ds = find_desc_set_locked(descriptor_set);
    BufferEntry *b = find_buffer_locked(buf);
    if (!ds || !b || (uint32_t)binding >= ds->binding_count) {
        unlock_state();
        return 0;
    }

    VkDescriptorBufferInfo dbi;
    dbi.buffer = b->buffer;
    dbi.offset = 0;
    dbi.range = b->size;

    VkWriteDescriptorSet wds;
    memset(&wds, 0, sizeof(wds));
    wds.sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;
    wds.dstSet = ds->set;
    wds.dstBinding = (uint32_t)binding;
    wds.descriptorCount = 1;
    wds.descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    wds.pBufferInfo = &dbi;

    g_vk.dev_api.update_descriptor_sets(g_vk.device, 1, &wds, 0, NULL);
    ds->bound_buffers[binding] = buf;
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_destroy_descriptor_set(int64_t descriptor_set) {
    if (descriptor_set <= 0) return 0;
    lock_state();
    DescSetEntry *ds = find_desc_set_locked(descriptor_set);
    if (!ds) {
        unlock_state();
        return 0;
    }
    if (g_vk.device) {
        g_vk.dev_api.destroy_descriptor_pool(g_vk.device, ds->pool, NULL);
        g_vk.dev_api.destroy_descriptor_set_layout(g_vk.device, ds->layout, NULL);
    }
    memset(ds, 0, sizeof(*ds));
    unlock_state();
    return 1;
}

/* ============================================================================
 * Command Recording, Barriers, Submission, and Fences
 * ============================================================================ */

static int64_t begin_compute_internal_locked(int allow_under_async_session) {
    if (!allow_under_async_session && g_vk.async_compute_session_active) {
        set_last_error_locked("begin_compute: async compute session owns this device");
        return 0;
    }
    if (!allow_under_async_session && g_vk.quarantined_count > 0) {
        set_last_error_locked("begin_compute: prior completion is unknown");
        return 0;
    }
    if (!g_vk.device || g_vk.device_generation_quarantined) {
        set_last_error_locked("begin_compute: Vulkan device not initialised");
        return 0;
    }
    size_t slot = MAX_COMMANDS;
    for (size_t i = 0; i < MAX_COMMANDS; i++) {
        if (g_vk.commands[i].handle == 0) { slot = i; break; }
    }
    if (slot == MAX_COMMANDS) {
        set_last_error_locked("begin_compute: command table full");
        return 0;
    }

    VkCommandBufferAllocateInfo cbai;
    memset(&cbai, 0, sizeof(cbai));
    cbai.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO;
    cbai.commandPool = g_vk.command_pool;
    cbai.level = VK_COMMAND_BUFFER_LEVEL_PRIMARY;
    cbai.commandBufferCount = 1;

    VkCommandBuffer cmd = NULL;
    if (g_vk.dev_api.allocate_command_buffers(g_vk.device, &cbai, &cmd) != VK_SUCCESS || !cmd) {
        set_last_error_locked("begin_compute: vkAllocateCommandBuffers failed");
        return 0;
    }

    VkCommandBufferBeginInfo cbbi;
    memset(&cbbi, 0, sizeof(cbbi));
    cbbi.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO;
    cbbi.flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;

    if (g_vk.dev_api.begin_command_buffer(cmd, &cbbi) != VK_SUCCESS) {
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &cmd);
        set_last_error_locked("begin_compute: vkBeginCommandBuffer failed");
        return 0;
    }

    int64_t h = alloc_handle_locked();
    if (h <= 0) {
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &cmd);
        return 0;
    }
    g_vk.commands[slot].handle = h;
    g_vk.commands[slot].cmd = cmd;
    g_vk.commands[slot].bound_pipeline = 0;
    g_vk.commands[slot].ended = 0;
    g_vk.commands[slot].needs_compute_barrier = 0;
    g_vk.commands[slot].retained_bytes = 0;
    return h;
}

SPL_VK_EXPORT int64_t rt_vulkan_begin_compute(void) {
    lock_state();
    int64_t h = begin_compute_internal_locked(0);
    unlock_state();
    return h;
}

SPL_VK_EXPORT int64_t rt_vulkan_bind_pipeline(int64_t cmd, int64_t pipe) {
    lock_state();
    CommandEntry *c = find_command_locked(cmd);
    PipelineEntry *p = find_pipeline_locked(pipe);
    if (!c || !p || !g_vk.device) {
        unlock_state();
        return 0;
    }
    g_vk.dev_api.cmd_bind_pipeline(c->cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p->pipeline);
    c->bound_pipeline = pipe;
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_bind_descriptors(int64_t cmd, int64_t descriptor_set) {
    lock_state();
    CommandEntry *c = find_command_locked(cmd);
    DescSetEntry *ds = find_desc_set_locked(descriptor_set);
    if (!c || !ds || !g_vk.device) {
        unlock_state();
        return 0;
    }
    PipelineEntry *p = find_pipeline_locked(c->bound_pipeline);
    if (!p) {
        unlock_state();
        return 0;
    }
    g_vk.dev_api.cmd_bind_descriptor_sets(
        c->cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p->pipe_layout,
        0, 1, &ds->set, 0, NULL);
    for (uint32_t i = 0; i < ds->binding_count && i < MAX_SHADER_BINDINGS; i++) {
        if (ds->bound_buffers[i] > 0) {
            BufferEntry *b = find_buffer_locked(ds->bound_buffers[i]);
            if (b) c->retained_bytes += b->size;
        }
    }
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_push_constants_raw(int64_t cmd, int64_t pipe, int64_t data_ptr, int64_t byte_count) {
    if (data_ptr == 0 || byte_count < 0 || byte_count > 64 * 1024 * 1024) return 0;
    lock_state();
    CommandEntry *c = find_command_locked(cmd);
    PipelineEntry *p = find_pipeline_locked(pipe);
    if (!c || !p || !g_vk.device) {
        unlock_state();
        return 0;
    }
    if (p->push_constant_size == 0) {
        unlock_state();
        return 1;
    }
    if ((uint64_t)byte_count < (uint64_t)p->push_constant_size) {
        unlock_state();
        return 0;
    }
    g_vk.dev_api.cmd_push_constants(
        c->cmd, p->pipe_layout, VK_SHADER_STAGE_COMPUTE_BIT,
        0, p->push_constant_size, (const void *)(uintptr_t)data_ptr);
    unlock_state();
    return 1;
}

static void emit_compute_barrier_locked(VkCommandBuffer vk_cmd) {
    VkMemoryBarrier barrier;
    memset(&barrier, 0, sizeof(barrier));
    barrier.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER;
    barrier.srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT;
    barrier.dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT |
                            VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_HOST_READ_BIT;
    g_vk.dev_api.cmd_pipeline_barrier(
        vk_cmd,
        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT | VK_PIPELINE_STAGE_TRANSFER_BIT | VK_PIPELINE_STAGE_HOST_BIT,
        0, 1, &barrier, 0, NULL, 0, NULL);
}

SPL_VK_EXPORT int64_t rt_vulkan_dispatch(int64_t cmd, int64_t x, int64_t y, int64_t z) {
    if (x < 0 || y < 0 || z < 0) return 0;
    lock_state();
    CommandEntry *c = find_command_locked(cmd);
    if (!c || !g_vk.device) {
        set_last_error_locked("dispatch: unknown command handle");
        unlock_state();
        return 0;
    }
    g_vk.dev_api.cmd_dispatch(c->cmd, (uint32_t)x, (uint32_t)y, (uint32_t)z);
    emit_compute_barrier_locked(c->cmd);
    c->needs_compute_barrier = 0;
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_dispatch_nobarrier(int64_t cmd, int64_t x, int64_t y, int64_t z) {
    if (x < 0 || y < 0 || z < 0) return 0;
    lock_state();
    CommandEntry *c = find_command_locked(cmd);
    if (!c || !g_vk.device) {
        unlock_state();
        return 0;
    }
    g_vk.dev_api.cmd_dispatch(c->cmd, (uint32_t)x, (uint32_t)y, (uint32_t)z);
    c->needs_compute_barrier = 1;
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_cmd_compute_barrier(int64_t cmd) {
    lock_state();
    CommandEntry *c = find_command_locked(cmd);
    if (!c || !g_vk.device) {
        unlock_state();
        return 0;
    }
    emit_compute_barrier_locked(c->cmd);
    c->needs_compute_barrier = 0;
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_end_compute(int64_t cmd) {
    lock_state();
    CommandEntry *c = find_command_locked(cmd);
    if (!c || !g_vk.device) {
        set_last_error_locked("end_compute: unknown command handle");
        unlock_state();
        return 0;
    }
    if (c->needs_compute_barrier) {
        emit_compute_barrier_locked(c->cmd);
        c->needs_compute_barrier = 0;
    }
    VkResult res = g_vk.dev_api.end_command_buffer(c->cmd);
    if (res == VK_SUCCESS) c->ended = 1;
    unlock_state();
    return res == VK_SUCCESS ? 1 : 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_discard_command(int64_t cmd) {
    if (cmd <= 0) return 0;
    lock_state();
    if (g_vk.async_compute_session_active) {
        set_last_error_locked("discard_command: async compute session owns this command");
        unlock_state();
        return 0;
    }
    CommandEntry *c = find_command_locked(cmd);
    if (!c || !g_vk.device) {
        set_last_error_locked("discard_command: unknown command handle");
        unlock_state();
        return 0;
    }
    g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
    memset(c, 0, sizeof(*c));
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_fence_submission_supported(void) {
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_accepted_compute_submit_count(void) {
    lock_state();
    int64_t cnt = g_vk.accepted_compute_submit_count;
    unlock_state();
    return cnt;
}

SPL_VK_EXPORT int64_t rt_vulkan_submit_and_wait_fence(int64_t cmd) {
    if (cmd <= 0) return 0;
    lock_state();
    if (g_vk.async_compute_session_active) {
        set_last_error_locked("submit_and_wait_fence: async compute session owns direct submission");
        unlock_state();
        return 0;
    }
    CommandEntry *c = find_command_locked(cmd);
    if (!c || !g_vk.device) {
        set_last_error_locked("submit_and_wait_fence: unknown command handle");
        unlock_state();
        return 0;
    }
    size_t fslot = MAX_FENCES;
    for (size_t i = 0; i < MAX_FENCES; i++) {
        if (g_vk.fences[i].handle == 0) { fslot = i; break; }
    }
    if (fslot == MAX_FENCES) {
        set_last_error_locked("submit_and_wait_fence: fence table full");
        unlock_state();
        return 0;
    }

    VkFenceCreateInfo fci;
    memset(&fci, 0, sizeof(fci));
    fci.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO;
    VkFence fence = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_fence(g_vk.device, &fci, NULL, &fence) != VK_SUCCESS || fence == VK_NULL_HANDLE) {
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
        memset(c, 0, sizeof(*c));
        set_last_error_locked("submit_and_wait_fence: vkCreateFence failed");
        unlock_state();
        return 0;
    }

    VkSubmitInfo si;
    memset(&si, 0, sizeof(si));
    si.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO;
    si.commandBufferCount = 1;
    si.pCommandBuffers = &c->cmd;

    VkResult sub_res = g_vk.dev_api.queue_submit(g_vk.compute_queue, 1, &si, fence);
    if (sub_res != VK_SUCCESS) {
        g_vk.dev_api.destroy_fence(g_vk.device, fence, NULL);
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
        memset(c, 0, sizeof(*c));
        set_last_error_locked("submit_and_wait_fence: vkQueueSubmit failed");
        unlock_state();
        return 0;
    }

    g_vk.accepted_compute_submit_count++;
    VkCommandBuffer vk_cmd = c->cmd;
    memset(c, 0, sizeof(*c));

    /* Wait outside state lock */
    VkDevice dev = g_vk.device;
    PFN_vkWaitForFences wait_fn = g_vk.dev_api.wait_for_fences;
    unlock_state();

    VkResult wait_res = wait_fn(dev, 1, &fence, VK_TRUE, UINT64_MAX);

    lock_state();
    if (wait_res != VK_SUCCESS) {
        set_last_error_locked("submit_and_wait_fence: wait failed (completion unknown)");
        if (g_vk.quarantined_count < MAX_QUARANTINED) {
            QuarantinedSubmission *q = &g_vk.quarantined[g_vk.quarantined_count++];
            q->cmd = vk_cmd;
            q->fence = fence;
            q->wait_handle = 0;
            q->is_async_session_fence = 0;
        }
        unlock_state();
        return -1;
    }

    g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &vk_cmd);
    int64_t fh = alloc_handle_locked();
    if (fh <= 0) {
        g_vk.dev_api.destroy_fence(g_vk.device, fence, NULL);
        unlock_state();
        return 0;
    }
    /* Re-find free fence slot in case table changed while unlocked */
    fslot = MAX_FENCES;
    for (size_t i = 0; i < MAX_FENCES; i++) {
        if (g_vk.fences[i].handle == 0) { fslot = i; break; }
    }
    if (fslot == MAX_FENCES) {
        g_vk.dev_api.destroy_fence(g_vk.device, fence, NULL);
        unlock_state();
        return 0;
    }
    g_vk.fences[fslot].handle = fh;
    g_vk.fences[fslot].fence = fence;
    g_vk.fences[fslot].in_use_by_wait = 0;
    unlock_state();
    return fh;
}

SPL_VK_EXPORT int64_t rt_vulkan_submit_and_wait(int64_t cmd) {
    int64_t fh = rt_vulkan_submit_and_wait_fence(cmd);
    if (fh <= 0) return 0;
    rt_vulkan_destroy_fence(fh);
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_create_external_semaphore(void) {
#ifdef _WIN32
    return 0;
#else
    lock_state();
    if (!g_vk.device || g_vk.device_generation_quarantined) {
        set_last_error_locked("create_external_semaphore: Vulkan device not initialised");
        unlock_state();
        return 0;
    }
    if (!g_vk.supports_external_semaphore_fd || !g_vk.dev_api.create_semaphore ||
        !g_vk.dev_api.destroy_semaphore || !g_vk.dev_api.get_semaphore_fd_khr) {
        set_last_error_locked("create_external_semaphore: VK_KHR_external_semaphore_fd is not supported on this device");
        unlock_state();
        return 0;
    }
    size_t slot = MAX_SEMAPHORES;
    for (size_t i = 0; i < MAX_SEMAPHORES; i++) {
        if (g_vk.semaphores[i].handle == 0) { slot = i; break; }
    }
    if (slot == MAX_SEMAPHORES) {
        set_last_error_locked("create_external_semaphore: semaphore table full");
        unlock_state();
        return 0;
    }

    VkExportSemaphoreCreateInfo export_info;
    memset(&export_info, 0, sizeof(export_info));
    export_info.sType = VK_STRUCTURE_TYPE_EXPORT_SEMAPHORE_CREATE_INFO;
    export_info.handleTypes = VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD_BIT;

    VkSemaphoreCreateInfo sci;
    memset(&sci, 0, sizeof(sci));
    sci.sType = VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO;
    sci.pNext = &export_info;

    VkSemaphore sem = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_semaphore(g_vk.device, &sci, NULL, &sem) != VK_SUCCESS || sem == VK_NULL_HANDLE) {
        set_last_error_locked("create_external_semaphore: vkCreateSemaphore failed");
        unlock_state();
        return 0;
    }
    int64_t h = alloc_handle_locked();
    if (h <= 0) {
        g_vk.dev_api.destroy_semaphore(g_vk.device, sem, NULL);
        unlock_state();
        return 0;
    }
    g_vk.semaphores[slot].handle = h;
    g_vk.semaphores[slot].semaphore = sem;
    g_vk.semaphores[slot].is_external = 1;
    unlock_state();
    return h;
#endif
}

SPL_VK_EXPORT int64_t rt_vulkan_export_semaphore_fd(int64_t sem) {
#ifdef _WIN32
    (void)sem;
    return -1;
#else
    if (sem <= 0) return -1;
    lock_state();
    SemaphoreEntry *s = find_semaphore_locked(sem);
    if (!s || !s->is_external || !g_vk.device || !g_vk.supports_external_semaphore_fd || !g_vk.dev_api.get_semaphore_fd_khr) {
        set_last_error_locked("export_semaphore_fd: invalid external semaphore or VK_KHR_external_semaphore_fd unavailable");
        unlock_state();
        return -1;
    }
    VkSemaphoreGetFdInfoKHR info;
    memset(&info, 0, sizeof(info));
    info.sType = VK_STRUCTURE_TYPE_SEMAPHORE_GET_FD_INFO_KHR;
    info.semaphore = s->semaphore;
    info.handleType = VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD_BIT;
    int fd = -1;
    VkResult res = g_vk.dev_api.get_semaphore_fd_khr(g_vk.device, &info, &fd);
    if (res != VK_SUCCESS || fd < 0) {
        set_last_error_locked("export_semaphore_fd: vkGetSemaphoreFdKHR failed");
        unlock_state();
        return -1;
    }
    unlock_state();
    return (int64_t)fd;
#endif
}

SPL_VK_EXPORT int64_t rt_vulkan_destroy_semaphore(int64_t sem) {
    if (sem <= 0) return 0;
    lock_state();
    SemaphoreEntry *s = find_semaphore_locked(sem);
    if (!s) {
        unlock_state();
        return 0;
    }
    if (g_vk.device && g_vk.dev_api.destroy_semaphore && s->semaphore != VK_NULL_HANDLE) {
        g_vk.dev_api.destroy_semaphore(g_vk.device, s->semaphore, NULL);
    }
    memset(s, 0, sizeof(*s));
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_submit_with_semaphores(int64_t cmd, int64_t wait_sem, int64_t signal_sem) {
    if (cmd <= 0) return 0;
    lock_state();
    if (g_vk.async_compute_session_active) {
        set_last_error_locked("submit_with_semaphores: async compute session owns submission");
        unlock_state();
        return 0;
    }
    CommandEntry *c = find_command_locked(cmd);
    if (!c || !g_vk.device) {
        set_last_error_locked("submit_with_semaphores: unknown command handle");
        unlock_state();
        return 0;
    }
    VkSemaphore wait_vk = VK_NULL_HANDLE;
    if (wait_sem > 0) {
        SemaphoreEntry *ws = find_semaphore_locked(wait_sem);
        if (!ws) {
            set_last_error_locked("submit_with_semaphores: unknown wait_sem");
            unlock_state();
            return 0;
        }
        wait_vk = ws->semaphore;
    }
    VkSemaphore signal_vk = VK_NULL_HANDLE;
    if (signal_sem > 0) {
        SemaphoreEntry *ss = find_semaphore_locked(signal_sem);
        if (!ss) {
            set_last_error_locked("submit_with_semaphores: unknown signal_sem");
            unlock_state();
            return 0;
        }
        signal_vk = ss->semaphore;
    }
    size_t fslot = MAX_FENCES;
    for (size_t i = 0; i < MAX_FENCES; i++) {
        if (g_vk.fences[i].handle == 0) { fslot = i; break; }
    }
    if (fslot == MAX_FENCES) {
        set_last_error_locked("submit_with_semaphores: fence table full");
        unlock_state();
        return 0;
    }

    VkFenceCreateInfo fci;
    memset(&fci, 0, sizeof(fci));
    fci.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO;
    VkFence fence = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_fence(g_vk.device, &fci, NULL, &fence) != VK_SUCCESS || fence == VK_NULL_HANDLE) {
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
        memset(c, 0, sizeof(*c));
        set_last_error_locked("submit_with_semaphores: vkCreateFence failed");
        unlock_state();
        return 0;
    }

    VkFlags wait_stage = VK_PIPELINE_STAGE_ALL_COMMANDS_BIT;
    VkSubmitInfo si;
    memset(&si, 0, sizeof(si));
    si.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO;
    si.commandBufferCount = 1;
    si.pCommandBuffers = &c->cmd;
    if (wait_vk != VK_NULL_HANDLE) {
        si.waitSemaphoreCount = 1;
        si.pWaitSemaphores = &wait_vk;
        si.pWaitDstStageMask = &wait_stage;
    }
    if (signal_vk != VK_NULL_HANDLE) {
        si.signalSemaphoreCount = 1;
        si.pSignalSemaphores = &signal_vk;
    }

    VkResult sub_res = g_vk.dev_api.queue_submit(g_vk.compute_queue, 1, &si, fence);
    if (sub_res != VK_SUCCESS) {
        g_vk.dev_api.destroy_fence(g_vk.device, fence, NULL);
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
        memset(c, 0, sizeof(*c));
        set_last_error_locked("submit_with_semaphores: vkQueueSubmit failed");
        unlock_state();
        return 0;
    }

    g_vk.accepted_compute_submit_count++;
    VkCommandBuffer vk_cmd = c->cmd;
    memset(c, 0, sizeof(*c));

    VkDevice dev = g_vk.device;
    PFN_vkWaitForFences wait_fn = g_vk.dev_api.wait_for_fences;
    unlock_state();

    VkResult wait_res = wait_fn(dev, 1, &fence, VK_TRUE, UINT64_MAX);

    lock_state();
    if (wait_res != VK_SUCCESS) {
        set_last_error_locked("submit_with_semaphores: wait failed (completion unknown)");
        if (g_vk.quarantined_count < MAX_QUARANTINED) {
            QuarantinedSubmission *q = &g_vk.quarantined[g_vk.quarantined_count++];
            q->cmd = vk_cmd;
            q->fence = fence;
            q->wait_handle = 0;
            q->is_async_session_fence = 0;
        }
        unlock_state();
        return -1;
    }

    g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &vk_cmd);
    int64_t fh = alloc_handle_locked();
    if (fh <= 0) {
        g_vk.dev_api.destroy_fence(g_vk.device, fence, NULL);
        unlock_state();
        return 0;
    }
    fslot = MAX_FENCES;
    for (size_t i = 0; i < MAX_FENCES; i++) {
        if (g_vk.fences[i].handle == 0) { fslot = i; break; }
    }
    if (fslot == MAX_FENCES) {
        g_vk.dev_api.destroy_fence(g_vk.device, fence, NULL);
        unlock_state();
        return 0;
    }
    g_vk.fences[fslot].handle = fh;
    g_vk.fences[fslot].fence = fence;
    g_vk.fences[fslot].in_use_by_wait = 0;
    unlock_state();
    return fh;
}

SPL_VK_EXPORT int64_t rt_vulkan_submit_no_wait(int64_t cmd) {
    if (cmd <= 0) return 0;
    lock_state();
    if (g_vk.async_compute_session_active) {
        set_last_error_locked("submit_no_wait: async compute session owns direct submission");
        unlock_state();
        return 0;
    }
    CommandEntry *c = find_command_locked(cmd);
    if (!c || !g_vk.device || g_vk.quarantined_count >= MAX_QUARANTINED) {
        set_last_error_locked("submit_no_wait: unknown command handle or quarantine full");
        unlock_state();
        return 0;
    }
    VkFenceCreateInfo fci;
    memset(&fci, 0, sizeof(fci));
    fci.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO;
    VkFence fence = VK_NULL_HANDLE;
    if (g_vk.dev_api.create_fence(g_vk.device, &fci, NULL, &fence) != VK_SUCCESS || fence == VK_NULL_HANDLE) {
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
        memset(c, 0, sizeof(*c));
        set_last_error_locked("submit_no_wait: vkCreateFence failed");
        unlock_state();
        return 0;
    }
    VkSubmitInfo si;
    memset(&si, 0, sizeof(si));
    si.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO;
    si.commandBufferCount = 1;
    si.pCommandBuffers = &c->cmd;

    VkResult res = g_vk.dev_api.queue_submit(g_vk.compute_queue, 1, &si, fence);
    if (res != VK_SUCCESS) {
        g_vk.dev_api.destroy_fence(g_vk.device, fence, NULL);
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
        memset(c, 0, sizeof(*c));
        set_last_error_locked("submit_no_wait: vkQueueSubmit failed");
        unlock_state();
        return 0;
    }

    int64_t fh = alloc_handle_locked();
    if (fh <= 0) {
        QuarantinedSubmission *q = &g_vk.quarantined[g_vk.quarantined_count++];
        q->cmd = c->cmd;
        q->fence = fence;
        q->wait_handle = 0;
        q->is_async_session_fence = 0;
        memset(c, 0, sizeof(*c));
        unlock_state();
        return -1;
    }
    g_vk.accepted_compute_submit_count++;
    QuarantinedSubmission *q = &g_vk.quarantined[g_vk.quarantined_count++];
    q->cmd = c->cmd;
    q->fence = fence;
    q->wait_handle = fh;
    q->is_async_session_fence = 0;
    memset(c, 0, sizeof(*c));
    unlock_state();
    return fh;
}

SPL_VK_EXPORT int64_t rt_vulkan_wait_fence(int64_t fence, int64_t timeout_ns) {
    if (fence <= 0) return 0;
    uint64_t timeout = timeout_ns < 0 ? UINT64_MAX : (uint64_t)timeout_ns;

    lock_state();
    if (!g_vk.device) {
        unlock_state();
        return 0;
    }
    VkFence vk_fence = VK_NULL_HANDLE;
    FenceEntry *fe = find_fence_locked(fence);
    if (fe) {
        vk_fence = fe->fence;
    } else {
        for (uint32_t i = 0; i < g_vk.quarantined_count; i++) {
            if (g_vk.quarantined[i].wait_handle == fence) {
                if (g_vk.quarantined[i].is_async_session_fence) {
                    unlock_state();
                    return 0;
                }
                vk_fence = g_vk.quarantined[i].fence;
                break;
            }
        }
    }
    if (vk_fence == VK_NULL_HANDLE) {
        unlock_state();
        return 0;
    }
    VkDevice dev = g_vk.device;
    PFN_vkWaitForFences wait_fn = g_vk.dev_api.wait_for_fences;
    unlock_state();

    VkResult res = wait_fn(dev, 1, &vk_fence, VK_TRUE, timeout);
    if (res != VK_SUCCESS) {
        return 0;
    }

    lock_state();
    for (uint32_t i = 0; i < g_vk.quarantined_count; i++) {
        if (!g_vk.quarantined[i].is_async_session_fence &&
            (g_vk.quarantined[i].wait_handle == fence || g_vk.quarantined[i].fence == vk_fence)) {
            VkCommandBuffer completed_cmd = g_vk.quarantined[i].cmd;
            int64_t wh = g_vk.quarantined[i].wait_handle;
            g_vk.quarantined[i] = g_vk.quarantined[--g_vk.quarantined_count];
            memset(&g_vk.quarantined[g_vk.quarantined_count], 0, sizeof(QuarantinedSubmission));
            if (g_vk.device && completed_cmd) {
                g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &completed_cmd);
            }
            if (wh > 0) {
                size_t fslot = MAX_FENCES;
                for (size_t s = 0; s < MAX_FENCES; s++) {
                    if (g_vk.fences[s].handle == 0) { fslot = s; break; }
                }
                if (fslot < MAX_FENCES) {
                    g_vk.fences[fslot].handle = wh;
                    g_vk.fences[fslot].fence = vk_fence;
                    g_vk.fences[fslot].in_use_by_wait = 0;
                } else {
                    if (g_vk.device && vk_fence != VK_NULL_HANDLE) {
                        g_vk.dev_api.destroy_fence(g_vk.device, vk_fence, NULL);
                    }
                    if (g_vk.retired_fence_count < MAX_RETIRED_FENCES) {
                        g_vk.retired_fences[g_vk.retired_fence_count++] = wh;
                    }
                }
            } else if (g_vk.device && vk_fence != VK_NULL_HANDLE) {
                g_vk.dev_api.destroy_fence(g_vk.device, vk_fence, NULL);
            }
            break;
        }
    }
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_destroy_fence(int64_t fence) {
    if (fence <= 0) return 0;
    lock_state();
    FenceEntry *fe = find_fence_locked(fence);
    if (fe) {
        if (g_vk.device && fe->fence != VK_NULL_HANDLE) {
            g_vk.dev_api.destroy_fence(g_vk.device, fe->fence, NULL);
        }
        memset(fe, 0, sizeof(*fe));
        unlock_state();
        return 1;
    }
    for (uint32_t i = 0; i < g_vk.quarantined_count; i++) {
        if (g_vk.quarantined[i].wait_handle == fence) {
            if (g_vk.quarantined[i].is_async_session_fence) {
                unlock_state();
                return 0;
            }
            g_vk.quarantined[i].wait_handle = 0;
            unlock_state();
            return 1;
        }
    }
    for (uint32_t i = 0; i < g_vk.retired_fence_count; i++) {
        if (g_vk.retired_fences[i] == fence) {
            g_vk.retired_fences[i] = g_vk.retired_fences[--g_vk.retired_fence_count];
            unlock_state();
            return 1;
        }
    }
    unlock_state();
    return 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_wait_idle(void) {
    lock_state();
    if (g_vk.async_compute_session_active) {
        set_last_error_locked("wait_idle: use explicit async session recovery");
        unlock_state();
        return 0;
    }
    if (!g_vk.device) {
        unlock_state();
        return 0;
    }
    VkDevice dev = g_vk.device;
    PFN_vkDeviceWaitIdle idle_fn = g_vk.dev_api.device_wait_idle;
    unlock_state();

    VkResult res = idle_fn(dev);
    if (res != VK_SUCCESS) return 0;

    lock_state();
    clean_quarantined_compute_locked();
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_dependency_quarantine_lock(void) {
    lock_quarantine();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_dependency_quarantine_unlock(void) {
    unlock_quarantine();
    return 1;
}

/* ============================================================================
 * Bounded Asynchronous Compute Submission Ring (v1)
 * ============================================================================ */

enum {
    SLOT_FREE = 0,
    SLOT_RECORDING = 1,
    SLOT_SUBMITTING = 2,
    SLOT_SUBMITTED = 3,
    SLOT_COMPLETED = 4,
    SLOT_RETIRING = 5,
    SLOT_UNKNOWN = 6
};

enum {
    METRIC_OFFER = 0,
    METRIC_POLL = 1,
    METRIC_WAIT = 2,
    METRIC_RETIRE = 3,
    METRIC_FRAME = 4
};

typedef struct LatencyStats {
    int64_t count;
    int64_t last;
    int64_t total;
    int64_t samples[64];
    size_t cursor;
} LatencyStats;

typedef struct AsyncSlot {
    uint64_t generation;
    int64_t token;
    int64_t command;
    int64_t fence;
    int64_t sequence;
    int64_t offered_ns;
    int64_t retained_bytes;
    int state;
} AsyncSlot;

typedef struct AsyncSession {
    int active;
    int64_t handle;
    int64_t device_token;
    size_t capacity;
    int accepting;
    AsyncSlot slots[ASYNC_MAX_CAPACITY];
    int64_t next_sequence;
    int64_t published_sequence;
    int64_t retired_sequences[ASYNC_MAX_CAPACITY];
    size_t retired_seq_count;
    int64_t bounded_waits;
    int64_t backpressure_events;
    int64_t max_in_flight;
    uint64_t wait_timeout_ns;

    int64_t attempted;
    int64_t accepted;
    int64_t rejected;
    int64_t ambiguous;
    int64_t polls;
    int64_t poll_pending;
    int64_t poll_complete;
    int64_t poll_failed;
    int64_t retirements;
    int64_t cancellations;
    int64_t retained_bytes;
    int64_t released_bytes;
    int64_t recovery_attempts;
    int64_t recoveries;
    int64_t quarantined;
    int64_t unknown_transitions;
    int64_t peak_retained_bytes;
    LatencyStats latencies[5];

    int64_t snapshot_token;
    int64_t snapshot[TELEMETRY_WORDS];
} AsyncSession;

static AsyncSession g_async_session;
static int64_t g_last_closed_session_id = 0;
static int64_t g_last_closed_snapshot[TELEMETRY_WORDS];
static int64_t g_terminal_snapshot_session = 0;
static int64_t g_terminal_snapshot_token = 0;
static int64_t g_terminal_snapshot[TELEMETRY_WORDS];

static void latency_record(LatencyStats *lat, int64_t ns) {
    int64_t v = ns < 0 ? 0 : ns;
    lat->last = v;
    lat->count++;
    lat->total += v;
    lat->samples[lat->cursor] = v;
    lat->cursor = (lat->cursor + 1) % 64;
}

static int64_t latency_percentile(const LatencyStats *lat, int pct) {
    size_t used = lat->count < 64 ? (size_t)lat->count : 64;
    if (used == 0) return 0;
    int64_t sorted[64];
    memcpy(sorted, lat->samples, used * sizeof(int64_t));
    for (size_t i = 1; i < used; i++) {
        int64_t key = sorted[i];
        size_t j = i;
        while (j > 0 && sorted[j - 1] > key) {
            sorted[j] = sorted[j - 1];
            j--;
        }
        sorted[j] = key;
    }
    size_t rank = (used * (size_t)pct + 99) / 100;
    if (rank == 0) rank = 1;
    if (rank > used) rank = used;
    return sorted[rank - 1];
}

static int slot_reset_for_reuse(AsyncSlot *s) {
    int ok = (s->generation < UINT64_MAX);
    if (ok) s->generation++;
    s->token = 0;
    s->command = 0;
    s->fence = 0;
    s->sequence = 0;
    s->offered_ns = 0;
    s->retained_bytes = 0;
    s->state = SLOT_FREE;
    return ok;
}

static int64_t session_in_flight_count(const AsyncSession *s) {
    int64_t n = 0;
    for (size_t i = 0; i < s->capacity; i++) {
        if (s->slots[i].state != SLOT_FREE) n++;
    }
    return n;
}

static int session_free_slot_index(const AsyncSession *s) {
    int64_t reserved = 0;
    for (size_t i = 0; i < s->capacity; i++) {
        if (s->slots[i].state == SLOT_RECORDING) reserved++;
    }
    if (s->next_sequence <= 0 || s->published_sequence < 0 ||
        s->next_sequence == INT64_MAX || s->next_sequence <= s->published_sequence ||
        s->next_sequence - s->published_sequence - 1 + reserved >= (int64_t)s->capacity) {
        return -1;
    }
    for (size_t i = 0; i < s->capacity; i++) {
        if (s->slots[i].state == SLOT_FREE) return (int)i;
    }
    return -1;
}

static int session_oldest_submitted_index(const AsyncSession *s) {
    int best = -1;
    int64_t best_seq = INT64_MAX;
    for (size_t i = 0; i < s->capacity; i++) {
        if (s->slots[i].state == SLOT_SUBMITTED && s->slots[i].sequence < best_seq) {
            best_seq = s->slots[i].sequence;
            best = (int)i;
        }
    }
    return best;
}

static void session_publish_contiguous(AsyncSession *s, int64_t sequence) {
    if (sequence <= s->published_sequence) return;
    if (s->retired_seq_count < ASYNC_MAX_CAPACITY) {
        int dup = 0;
        for (size_t i = 0; i < s->retired_seq_count; i++) {
            if (s->retired_sequences[i] == sequence) { dup = 1; break; }
        }
        if (!dup) s->retired_sequences[s->retired_seq_count++] = sequence;
    }
    for (;;) {
        int64_t next = s->published_sequence + 1;
        int found = -1;
        for (size_t i = 0; i < s->retired_seq_count; i++) {
            if (s->retired_sequences[i] == next) { found = (int)i; break; }
        }
        if (found < 0) break;
        s->retired_sequences[found] = s->retired_sequences[--s->retired_seq_count];
        s->published_sequence = next;
    }
}

static void session_build_telemetry_words(const AsyncSession *s, int64_t words[TELEMETRY_WORDS]) {
    memset(words, 0, sizeof(int64_t) * TELEMETRY_WORDS);
    words[0] = 1;
    words[1] = TELEMETRY_WORDS;
    words[2] = monotonic_now_ns();
    words[3] = (int64_t)s->capacity;
    words[4] = session_in_flight_count(s);
    words[5] = s->max_in_flight;
    words[6] = s->accepting ? 1 : 0;
    words[7] = s->attempted;
    words[8] = s->accepted;
    words[9] = s->rejected;
    words[10] = s->ambiguous;
    words[11] = s->polls;
    words[12] = s->poll_pending;
    words[13] = s->poll_complete;
    words[14] = s->poll_failed;
    words[15] = s->bounded_waits;
    words[16] = s->backpressure_events;
    words[17] = s->retirements;
    words[18] = s->cancellations;
    words[19] = s->retained_bytes;
    words[20] = s->released_bytes;
    words[21] = s->recovery_attempts;
    words[22] = s->recoveries;
    words[23] = s->published_sequence;
    words[24] = 0;
    words[25] = s->quarantined;
    int64_t unk = 0, live_bytes = 0;
    for (size_t i = 0; i < s->capacity; i++) {
        if (s->slots[i].state == SLOT_UNKNOWN) unk++;
        live_bytes += s->slots[i].retained_bytes;
    }
    words[26] = unk;
    words[27] = live_bytes;
    words[28] = (int64_t)s->wait_timeout_ns;
    words[29] = s->unknown_transitions;
    words[30] = s->quarantined != 0 ? 1 : 0;
    words[31] = s->peak_retained_bytes;
    for (int m = 0; m < 5; m++) {
        int base = 32 + m * 5;
        words[base + 0] = s->latencies[m].count;
        words[base + 1] = s->latencies[m].last;
        words[base + 2] = s->latencies[m].total;
        words[base + 3] = latency_percentile(&s->latencies[m], 50);
        words[base + 4] = latency_percentile(&s->latencies[m], 95);
    }
}

static int64_t async_poll_fence_hw(int64_t fence_handle) {
    lock_state();
    if (!g_vk.device) {
        unlock_state();
        return ASYNC_INVALID;
    }
    VkFence vk_fence = VK_NULL_HANDLE;
    for (uint32_t i = 0; i < g_vk.quarantined_count; i++) {
        if (g_vk.quarantined[i].wait_handle == fence_handle) {
            vk_fence = g_vk.quarantined[i].fence;
            break;
        }
    }
    if (vk_fence == VK_NULL_HANDLE) {
        unlock_state();
        return ASYNC_INVALID;
    }
    VkResult res = g_vk.dev_api.get_fence_status(g_vk.device, vk_fence);
    unlock_state();
    if (res == VK_SUCCESS) return ASYNC_RETIRED;
    if (res == VK_NOT_READY) return ASYNC_PENDING;
    return ASYNC_UNKNOWN;
}

static int64_t async_observe_fence_bounded_hw(int64_t fence_handle, uint64_t timeout_ns) {
    lock_state();
    if (!g_vk.device) {
        unlock_state();
        return ASYNC_INVALID;
    }
    VkFence vk_fence = VK_NULL_HANDLE;
    for (uint32_t i = 0; i < g_vk.quarantined_count; i++) {
        if (g_vk.quarantined[i].wait_handle == fence_handle) {
            vk_fence = g_vk.quarantined[i].fence;
            break;
        }
    }
    if (vk_fence == VK_NULL_HANDLE) {
        unlock_state();
        return ASYNC_INVALID;
    }
    VkDevice dev = g_vk.device;
    PFN_vkWaitForFences wait_fn = g_vk.dev_api.wait_for_fences;
    PFN_vkGetFenceStatus stat_fn = g_vk.dev_api.get_fence_status;
    unlock_state();

    if (wait_fn(dev, 1, &vk_fence, VK_TRUE, timeout_ns) == VK_SUCCESS)
        return ASYNC_RETIRED;
    VkResult st = stat_fn(dev, vk_fence);
    if (st == VK_SUCCESS) return ASYNC_RETIRED;
    if (st == VK_NOT_READY) return ASYNC_PENDING;
    return ASYNC_UNKNOWN;
}

static int64_t async_retire_fence_hw(int64_t fence_handle) {
    lock_state();
    if (!g_vk.device) {
        unlock_state();
        return ASYNC_INVALID;
    }
    uint32_t qidx = g_vk.quarantined_count;
    for (uint32_t i = 0; i < g_vk.quarantined_count; i++) {
        if (g_vk.quarantined[i].wait_handle == fence_handle) {
            qidx = i;
            break;
        }
    }
    if (qidx == g_vk.quarantined_count) {
        unlock_state();
        return ASYNC_INVALID;
    }
    VkFence vk_fence = g_vk.quarantined[qidx].fence;
    VkResult st = g_vk.dev_api.get_fence_status(g_vk.device, vk_fence);
    if (st == VK_SUCCESS) {
        VkCommandBuffer cmd = g_vk.quarantined[qidx].cmd;
        g_vk.quarantined[qidx] = g_vk.quarantined[--g_vk.quarantined_count];
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &cmd);
        g_vk.dev_api.destroy_fence(g_vk.device, vk_fence, NULL);
        unlock_state();
        return ASYNC_RETIRED;
    }
    unlock_state();
    if (st == VK_NOT_READY) return ASYNC_PENDING;
    return ASYNC_UNKNOWN;
}

static int64_t apply_ring_fence_observation(AsyncSession *s, int64_t token, int64_t fence, int64_t result) {
    AsyncSlot *slot = NULL;
    for (size_t i = 0; i < s->capacity; i++) {
        if (s->slots[i].token == token && s->slots[i].fence == fence) {
            slot = &s->slots[i];
            break;
        }
    }
    if (!slot) return ASYNC_INVALID;
    if (slot->state == SLOT_UNKNOWN) return ASYNC_UNKNOWN;
    if (slot->state != SLOT_SUBMITTED && slot->state != SLOT_COMPLETED) return ASYNC_INVALID;
    if (result == ASYNC_UNKNOWN) {
        slot->state = SLOT_UNKNOWN;
        s->unknown_transitions++;
        s->accepting = 0;
        return ASYNC_UNKNOWN;
    }
    if (result == ASYNC_RETIRED) slot->state = SLOT_COMPLETED;
    return slot->state == SLOT_COMPLETED ? ASYNC_RETIRED : result;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_supported(void) {
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_create_with_wait(int64_t capacity, int64_t timeout_ns) {
    if (capacity < 3 || capacity > ASYNC_MAX_CAPACITY || timeout_ns < 0 || timeout_ns > 1000000000LL)
        return 0;

    lock_async_op();
    lock_async();
    if (g_async_session.active) {
        unlock_async();
        unlock_async_op();
        return 0;
    }
    unlock_async();

    lock_state();
    int has_cmds = 0;
    for (size_t i = 0; i < MAX_COMMANDS; i++) {
        if (g_vk.commands[i].handle > 0) { has_cmds = 1; break; }
    }
    if (g_vk.async_compute_session_active || has_cmds || g_vk.quarantined_count > 0) {
        set_last_error_locked("async_session_create: direct compute owner is already live");
        unlock_state();
        unlock_async_op();
        return 0;
    }
    if (!g_vk.device || g_vk.device_generation_quarantined || g_vk.selected_device_token <= 0) {
        set_last_error_locked("async_session_create: Vulkan device not initialised");
        unlock_state();
        unlock_async_op();
        return 0;
    }
    int64_t sh = alloc_handle_locked();
    if (sh <= 0) {
        set_last_error_locked("async_session_create: handle allocation exhausted");
        unlock_state();
        unlock_async_op();
        return 0;
    }
    int64_t dev_tok = g_vk.selected_device_token;
    g_vk.async_compute_session_active = 1;
    unlock_state();

    lock_async();
    memset(&g_async_session, 0, sizeof(g_async_session));
    g_async_session.active = 1;
    g_async_session.handle = sh;
    g_async_session.device_token = dev_tok;
    g_async_session.capacity = (size_t)capacity;
    g_async_session.accepting = 1;
    g_async_session.next_sequence = 1;
    g_async_session.wait_timeout_ns = (uint64_t)timeout_ns;
    for (size_t i = 0; i < (size_t)capacity; i++) {
        g_async_session.slots[i].generation = 1;
        g_async_session.slots[i].state = SLOT_FREE;
    }
    unlock_async();
    unlock_async_op();
    return sh;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_create(int64_t capacity) {
    return rt_vulkan_async_session_create_with_wait(capacity, 1000000);
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_acquire(int64_t session) {
    lock_async_op();
    lock_async();
    if (!g_async_session.active || g_async_session.handle != session) {
        unlock_async();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    if (!g_async_session.accepting) {
        unlock_async();
        unlock_async_op();
        return ASYNC_CLOSED;
    }
    int free_idx = session_free_slot_index(&g_async_session);
    if (free_idx < 0) {
        g_async_session.backpressure_events++;
        int oldest = session_oldest_submitted_index(&g_async_session);
        if (oldest < 0) {
            unlock_async();
            unlock_async_op();
            return ASYNC_WOULD_BLOCK;
        }
        int64_t old_token = g_async_session.slots[oldest].token;
        int64_t old_fence = g_async_session.slots[oldest].fence;
        uint64_t wait_ns = g_async_session.wait_timeout_ns;
        unlock_async();

        int64_t t0 = monotonic_now_ns();
        int64_t polled = async_poll_fence_hw(old_fence);
        int64_t t1 = monotonic_now_ns();
        int64_t res = polled;
        int64_t w0 = 0, w1 = 0;
        if (polled == ASYNC_PENDING && wait_ns > 0) {
            w0 = monotonic_now_ns();
            res = async_observe_fence_bounded_hw(old_fence, wait_ns);
            w1 = monotonic_now_ns();
        }

        lock_async();
        if (!g_async_session.active || g_async_session.handle != session) {
            unlock_async();
            unlock_async_op();
            return ASYNC_UNKNOWN;
        }
        latency_record(&g_async_session.latencies[METRIC_POLL], t1 - t0);
        g_async_session.polls++;
        if (polled == ASYNC_PENDING) g_async_session.poll_pending++;
        else if (polled == ASYNC_RETIRED) g_async_session.poll_complete++;
        else g_async_session.poll_failed++;
        if (polled == ASYNC_PENDING && wait_ns > 0) {
            latency_record(&g_async_session.latencies[METRIC_WAIT], w1 - w0);
            g_async_session.bounded_waits++;
        }
        if (apply_ring_fence_observation(&g_async_session, old_token, old_fence, res) == ASYNC_UNKNOWN) {
            unlock_async();
            unlock_async_op();
            return ASYNC_UNKNOWN;
        }
        unlock_async();
        unlock_async_op();
        return ASYNC_WOULD_BLOCK;
    }

    int64_t dev_tok = g_async_session.device_token;
    unlock_async();

    lock_state();
    if (!g_vk.device || g_vk.device_generation_quarantined || g_vk.selected_device_token != dev_tok) {
        unlock_state();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    int64_t tok = alloc_handle_locked();
    int64_t cmd = tok > 0 ? begin_compute_internal_locked(1) : 0;
    if (tok <= 0 || cmd <= 0) {
        if (cmd > 0) {
            CommandEntry *c = find_command_locked(cmd);
            if (c) {
                g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
                memset(c, 0, sizeof(*c));
            }
        }
        unlock_state();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    unlock_state();

    lock_async();
    if (!g_async_session.active || g_async_session.handle != session ||
        g_async_session.slots[free_idx].state != SLOT_FREE) {
        unlock_async();
        lock_state();
        CommandEntry *c = find_command_locked(cmd);
        if (c && g_vk.device) {
            g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
            memset(c, 0, sizeof(*c));
        }
        unlock_state();
        unlock_async_op();
        return ASYNC_UNKNOWN;
    }
    AsyncSlot *slot = &g_async_session.slots[free_idx];
    slot->token = tok;
    slot->command = cmd;
    slot->offered_ns = monotonic_now_ns();
    slot->state = SLOT_RECORDING;
    int64_t inflight = session_in_flight_count(&g_async_session);
    if (inflight > g_async_session.max_in_flight) g_async_session.max_in_flight = inflight;
    unlock_async();
    unlock_async_op();
    return tok;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_command(int64_t session, int64_t token) {
    lock_async();
    int64_t cmd = ASYNC_INVALID;
    if (g_async_session.active && g_async_session.handle == session) {
        for (size_t i = 0; i < g_async_session.capacity; i++) {
            if (g_async_session.slots[i].token == token && g_async_session.slots[i].state == SLOT_RECORDING) {
                cmd = g_async_session.slots[i].command;
                break;
            }
        }
    }
    unlock_async();
    return cmd;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_submit(int64_t session, int64_t token) {
    lock_async_op();
    int64_t start_ns = monotonic_now_ns();

    lock_async();
    if (!g_async_session.active || g_async_session.handle != session) {
        unlock_async();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    if (!g_async_session.accepting || g_async_session.next_sequence <= 0 ||
        g_async_session.next_sequence == INT64_MAX) {
        g_async_session.accepting = 0;
        unlock_async();
        unlock_async_op();
        return ASYNC_CLOSED;
    }
    AsyncSlot *slot = NULL;
    for (size_t i = 0; i < g_async_session.capacity; i++) {
        if (g_async_session.slots[i].token == token &&
            g_async_session.slots[i].state == SLOT_RECORDING &&
            g_async_session.slots[i].command > 0) {
            slot = &g_async_session.slots[i];
            break;
        }
    }
    if (!slot) {
        unlock_async();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    slot->state = SLOT_SUBMITTING;
    int64_t cmd_h = slot->command;
    int64_t dev_tok = g_async_session.device_token;
    int64_t seq = g_async_session.next_sequence;
    unlock_async();

    lock_state();
    CommandEntry *c = find_command_locked(cmd_h);
    if (!g_vk.device || g_vk.selected_device_token != dev_tok || !c ||
        g_vk.quarantined_count >= MAX_QUARANTINED) {
        unlock_state();
        lock_async();
        if (g_async_session.active && g_async_session.handle == session) {
            for (size_t i = 0; i < g_async_session.capacity; i++) {
                if (g_async_session.slots[i].token == token && g_async_session.slots[i].state == SLOT_SUBMITTING) {
                    if (!slot_reset_for_reuse(&g_async_session.slots[i])) g_async_session.accepting = 0;
                }
            }
            g_async_session.attempted++;
            g_async_session.rejected++;
        }
        unlock_async();
        unlock_async_op();
        return ASYNC_INVALID;
    }

    int64_t fh = alloc_handle_locked();
    VkFence fence = VK_NULL_HANDLE;
    VkFenceCreateInfo fci;
    memset(&fci, 0, sizeof(fci));
    fci.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO;
    if (fh <= 0 || g_vk.dev_api.create_fence(g_vk.device, &fci, NULL, &fence) != VK_SUCCESS || fence == VK_NULL_HANDLE) {
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
        memset(c, 0, sizeof(*c));
        unlock_state();
        lock_async();
        if (g_async_session.active && g_async_session.handle == session) {
            for (size_t i = 0; i < g_async_session.capacity; i++) {
                if (g_async_session.slots[i].token == token && g_async_session.slots[i].state == SLOT_SUBMITTING) {
                    if (!slot_reset_for_reuse(&g_async_session.slots[i])) g_async_session.accepting = 0;
                }
            }
            g_async_session.attempted++;
            g_async_session.rejected++;
        }
        unlock_async();
        unlock_async_op();
        return fh <= 0 ? ASYNC_INVALID : 0;
    }

    VkCommandBuffer vk_cmd = c->cmd;
    int64_t retained_bytes = (int64_t)c->retained_bytes;
    memset(c, 0, sizeof(*c));

    VkSubmitInfo si;
    memset(&si, 0, sizeof(si));
    si.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO;
    si.commandBufferCount = 1;
    si.pCommandBuffers = &vk_cmd;

    VkResult sub_res = g_vk.dev_api.queue_submit(g_vk.compute_queue, 1, &si, fence);
    if (sub_res != VK_SUCCESS) {
        g_vk.dev_api.destroy_fence(g_vk.device, fence, NULL);
        g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &vk_cmd);
        set_last_error_locked("async_session_submit: vkQueueSubmit failed");
        unlock_state();
        lock_async();
        if (g_async_session.active && g_async_session.handle == session) {
            for (size_t i = 0; i < g_async_session.capacity; i++) {
                if (g_async_session.slots[i].token == token && g_async_session.slots[i].state == SLOT_SUBMITTING) {
                    if (!slot_reset_for_reuse(&g_async_session.slots[i])) g_async_session.accepting = 0;
                }
            }
            g_async_session.attempted++;
            g_async_session.rejected++;
        }
        unlock_async();
        unlock_async_op();
        return 0;
    }

    g_vk.accepted_compute_submit_count++;
    QuarantinedSubmission *q = &g_vk.quarantined[g_vk.quarantined_count++];
    q->cmd = vk_cmd;
    q->fence = fence;
    q->wait_handle = fh;
    q->is_async_session_fence = 1;
    unlock_state();

    lock_async();
    int64_t end_ns = monotonic_now_ns();
    if (!g_async_session.active || g_async_session.handle != session) {
        unlock_async();
        unlock_async_op();
        return ASYNC_UNKNOWN;
    }
    latency_record(&g_async_session.latencies[METRIC_OFFER], end_ns - start_ns);
    g_async_session.attempted++;
    slot = NULL;
    for (size_t i = 0; i < g_async_session.capacity; i++) {
        if (g_async_session.slots[i].token == token && token > 0) {
            slot = &g_async_session.slots[i];
            break;
        }
    }
    if (!slot) {
        g_async_session.accepting = 0;
        unlock_async();
        unlock_async_op();
        return ASYNC_UNKNOWN;
    }
    g_async_session.accepted++;
    g_async_session.retained_bytes += retained_bytes;
    slot->retained_bytes = retained_bytes;
    int64_t live = 0;
    for (size_t i = 0; i < g_async_session.capacity; i++) live += g_async_session.slots[i].retained_bytes;
    if (live > g_async_session.peak_retained_bytes) g_async_session.peak_retained_bytes = live;
    slot->fence = fh;
    slot->sequence = seq;
    g_async_session.next_sequence = seq + 1;
    slot->state = SLOT_SUBMITTED;
    unlock_async();
    unlock_async_op();
    return fh;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_poll(int64_t session, int64_t token) {
    int64_t start_ns = monotonic_now_ns();
    lock_async();
    if (!g_async_session.active || g_async_session.handle != session || token <= 0) {
        unlock_async();
        return ASYNC_INVALID;
    }
    int64_t fence = 0;
    int st = -1;
    for (size_t i = 0; i < g_async_session.capacity; i++) {
        if (g_async_session.slots[i].token == token) {
            st = g_async_session.slots[i].state;
            fence = g_async_session.slots[i].fence;
            break;
        }
    }
    if (st == SLOT_UNKNOWN) { unlock_async(); return ASYNC_UNKNOWN; }
    if (st == SLOT_COMPLETED) {
        g_async_session.polls++;
        g_async_session.poll_complete++;
        latency_record(&g_async_session.latencies[METRIC_POLL], monotonic_now_ns() - start_ns);
        unlock_async();
        return ASYNC_RETIRED;
    }
    if (st != SLOT_SUBMITTED) { unlock_async(); return ASYNC_INVALID; }
    unlock_async();

    int64_t hw_res = async_poll_fence_hw(fence);

    lock_async();
    if (!g_async_session.active || g_async_session.handle != session) {
        unlock_async();
        return ASYNC_INVALID;
    }
    int64_t out = apply_ring_fence_observation(&g_async_session, token, fence, hw_res);
    latency_record(&g_async_session.latencies[METRIC_POLL], monotonic_now_ns() - start_ns);
    g_async_session.polls++;
    if (out == ASYNC_PENDING) g_async_session.poll_pending++;
    else if (out == ASYNC_RETIRED) g_async_session.poll_complete++;
    else g_async_session.poll_failed++;
    unlock_async();
    return out;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_retire(int64_t session, int64_t token) {
    lock_async_op();
    int64_t start_ns = monotonic_now_ns();
    lock_async();
    if (!g_async_session.active || g_async_session.handle != session || token <= 0) {
        unlock_async();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    AsyncSlot *slot = NULL;
    for (size_t i = 0; i < g_async_session.capacity; i++) {
        if (g_async_session.slots[i].token == token) { slot = &g_async_session.slots[i]; break; }
    }
    if (!slot) {
        unlock_async();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    if (slot->state == SLOT_SUBMITTED) { unlock_async(); unlock_async_op(); return ASYNC_PENDING; }
    if (slot->state == SLOT_UNKNOWN) { unlock_async(); unlock_async_op(); return ASYNC_UNKNOWN; }
    if (slot->state != SLOT_COMPLETED) { unlock_async(); unlock_async_op(); return ASYNC_INVALID; }
    slot->state = SLOT_RETIRING;
    int64_t fence = slot->fence;
    int64_t seq = slot->sequence;
    unlock_async();

    int64_t res = async_retire_fence_hw(fence);

    lock_async();
    if (!g_async_session.active || g_async_session.handle != session) {
        unlock_async();
        unlock_async_op();
        return ASYNC_UNKNOWN;
    }
    slot = NULL;
    for (size_t i = 0; i < g_async_session.capacity; i++) {
        if (g_async_session.slots[i].token == token) { slot = &g_async_session.slots[i]; break; }
    }
    if (!slot) {
        unlock_async();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    int64_t end_ns = monotonic_now_ns();
    latency_record(&g_async_session.latencies[METRIC_RETIRE], end_ns - start_ns);
    if (res == ASYNC_RETIRED) {
        g_async_session.retirements++;
        g_async_session.released_bytes += slot->retained_bytes;
        latency_record(&g_async_session.latencies[METRIC_FRAME], end_ns - slot->offered_ns);
        session_publish_contiguous(&g_async_session, seq);
        if (!slot_reset_for_reuse(slot)) g_async_session.accepting = 0;
    } else if (res == ASYNC_PENDING) {
        slot->state = SLOT_COMPLETED;
    } else {
        g_async_session.accepting = 0;
        slot->state = SLOT_UNKNOWN;
    }
    unlock_async();
    unlock_async_op();
    return res;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_receipt(int64_t session, int64_t sequence) {
    lock_async();
    int64_t ok = (g_async_session.active && g_async_session.handle == session &&
                  sequence > 0 && sequence <= g_async_session.published_sequence) ? 1 : 0;
    unlock_async();
    return ok;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_cancel(int64_t session) {
    lock_async_op();
    lock_async();
    if (!g_async_session.active || g_async_session.handle != session) {
        unlock_async();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    if (g_async_session.accepting) g_async_session.cancellations++;
    g_async_session.accepting = 0;
    unlock_async();
    unlock_async_op();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_close(int64_t session) {
    lock_async_op();
    lock_async();
    if (!g_async_session.active || g_async_session.handle != session) {
        unlock_async();
        unlock_async_op();
        return 1;
    }
    g_async_session.accepting = 0;
    int64_t rec_cmds[ASYNC_MAX_CAPACITY];
    int64_t rec_toks[ASYNC_MAX_CAPACITY];
    size_t rec_count = 0;
    for (size_t i = 0; i < g_async_session.capacity; i++) {
        if (g_async_session.slots[i].state == SLOT_RECORDING) {
            g_async_session.slots[i].state = SLOT_SUBMITTING;
            rec_cmds[rec_count] = g_async_session.slots[i].command;
            rec_toks[rec_count] = g_async_session.slots[i].token;
            rec_count++;
        }
    }
    unlock_async();

    if (rec_count > 0) {
        lock_state();
        for (size_t i = 0; i < rec_count; i++) {
            CommandEntry *c = find_command_locked(rec_cmds[i]);
            if (c && g_vk.device) {
                g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &c->cmd);
                memset(c, 0, sizeof(*c));
            }
        }
        unlock_state();
    }

    lock_async();
    if (!g_async_session.active || g_async_session.handle != session) {
        unlock_async();
        unlock_async_op();
        return 1;
    }
    for (size_t r = 0; r < rec_count; r++) {
        for (size_t i = 0; i < g_async_session.capacity; i++) {
            if (g_async_session.slots[i].token == rec_toks[r] &&
                g_async_session.slots[i].state == SLOT_SUBMITTING) {
                if (!slot_reset_for_reuse(&g_async_session.slots[i]))
                    g_async_session.accepting = 0;
            }
        }
    }
    if (session_in_flight_count(&g_async_session) != 0) {
        int has_unk = 0;
        for (size_t i = 0; i < g_async_session.capacity; i++) {
            if (g_async_session.slots[i].state == SLOT_UNKNOWN) { has_unk = 1; break; }
        }
        unlock_async();
        unlock_async_op();
        return has_unk ? ASYNC_UNKNOWN : 0;
    }

    session_build_telemetry_words(&g_async_session, g_last_closed_snapshot);
    g_last_closed_snapshot[4] = 0;
    g_last_closed_session_id = session;
    memset(&g_async_session, 0, sizeof(g_async_session));
    unlock_async();

    lock_state();
    g_vk.async_compute_session_active = 0;
    unlock_state();
    unlock_async_op();
    return 1;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_capacity(int64_t session) {
    lock_async();
    int64_t cap = (g_async_session.active && g_async_session.handle == session)
                  ? (int64_t)g_async_session.capacity : 0;
    unlock_async();
    return cap;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_in_flight(int64_t session) {
    lock_async();
    int64_t n = (g_async_session.active && g_async_session.handle == session)
                ? session_in_flight_count(&g_async_session) : -1;
    unlock_async();
    return n;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_published_sequence(int64_t session) {
    lock_async();
    int64_t seq = (g_async_session.active && g_async_session.handle == session)
                  ? g_async_session.published_sequence : -1;
    unlock_async();
    return seq;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_recover(int64_t session) {
    lock_async_op();
    lock_async();
    if (!g_async_session.active || g_async_session.handle != session) {
        unlock_async();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    g_async_session.accepting = 0;
    g_async_session.recovery_attempts++;
    int64_t dev_tok = g_async_session.device_token;
    unlock_async();

    lock_state();
    if (!g_vk.device || g_vk.selected_device_token != dev_tok) {
        unlock_state();
        unlock_async_op();
        return ASYNC_UNKNOWN;
    }
    VkDevice dev = g_vk.device;
    PFN_vkDeviceWaitIdle idle_fn = g_vk.dev_api.device_wait_idle;
    unlock_state();

    if (idle_fn(dev) != VK_SUCCESS) {
        lock_state();
        set_last_error_locked("async_session_recover: vkDeviceWaitIdle failed");
        unlock_state();
        unlock_async_op();
        return ASYNC_UNKNOWN;
    }

    lock_state();
    clean_quarantined_compute_locked();
    for (size_t i = 0; i < MAX_COMMANDS; i++) {
        if (g_vk.commands[i].handle > 0) {
            g_vk.dev_api.free_command_buffers(g_vk.device, g_vk.command_pool, 1, &g_vk.commands[i].cmd);
            memset(&g_vk.commands[i], 0, sizeof(g_vk.commands[i]));
        }
    }
    unlock_state();

    lock_async();
    if (g_async_session.active && g_async_session.handle == session) {
        for (size_t i = 0; i < g_async_session.capacity; i++) {
            g_async_session.released_bytes += g_async_session.slots[i].retained_bytes;
            (void)slot_reset_for_reuse(&g_async_session.slots[i]);
        }
        g_async_session.retired_seq_count = 0;
        g_async_session.recoveries++;
    }
    unlock_async();
    unlock_async_op();
    return ASYNC_RETIRED;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_abandon_device(int64_t session) {
    lock_async_op();
    lock_async();
    if (!g_async_session.active || g_async_session.handle != session ||
        g_async_session.accepting ||
        g_async_session.recovery_attempts == g_async_session.recoveries) {
        unlock_async();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    int64_t dev_tok = g_async_session.device_token;
    unlock_async();

    lock_state();
    if (g_vk.device_generation_quarantined) {
        unlock_state();
        unlock_async_op();
        return ASYNC_WOULD_BLOCK;
    }
    if (!g_vk.device || g_vk.selected_device_token != dev_tok) {
        unlock_state();
        unlock_async_op();
        return ASYNC_INVALID;
    }
    g_vk.device_generation_quarantined = 1;
    g_vk.async_compute_session_active = 0;
    g_vk.selected_device_token = 0;
    unlock_state();

    lock_async();
    g_async_session.accepting = 0;
    g_async_session.quarantined = 1;
    session_build_telemetry_words(&g_async_session, g_last_closed_snapshot);
    g_last_closed_session_id = session;
    memset(&g_async_session, 0, sizeof(g_async_session));
    unlock_async();
    unlock_async_op();
    return ASYNC_QUARANTINED;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_snapshot(int64_t session) {
    lock_state();
    int64_t snap_tok = alloc_handle_locked();
    unlock_state();
    if (snap_tok <= 0) return ASYNC_INVALID;

    lock_async();
    if (g_async_session.active && g_async_session.handle == session) {
        session_build_telemetry_words(&g_async_session, g_async_session.snapshot);
        g_async_session.snapshot_token = snap_tok;
        unlock_async();
        return snap_tok;
    }
    if (g_last_closed_session_id == session && session > 0) {
        g_terminal_snapshot_session = session;
        g_terminal_snapshot_token = snap_tok;
        memcpy(g_terminal_snapshot, g_last_closed_snapshot, sizeof(g_terminal_snapshot));
        unlock_async();
        return snap_tok;
    }
    unlock_async();
    return ASYNC_INVALID;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_snapshot_word(int64_t session, int64_t snapshot, int64_t index) {
    if (snapshot <= 0 || index < 0 || index >= TELEMETRY_WORDS) return ASYNC_INVALID;
    lock_async();
    if (g_async_session.active && g_async_session.handle == session) {
        int64_t val = (g_async_session.snapshot_token == snapshot)
                      ? g_async_session.snapshot[index] : ASYNC_INVALID;
        unlock_async();
        return val;
    }
    if (g_terminal_snapshot_session == session && g_terminal_snapshot_token == snapshot) {
        int64_t val = g_terminal_snapshot[index];
        unlock_async();
        return val;
    }
    unlock_async();
    return ASYNC_INVALID;
}

SPL_VK_EXPORT int64_t rt_vulkan_async_session_static_origin_v1(int64_t session, int64_t expected_device_token) {
    /* A dynamically loaded provider DSO cannot attest static main-image origin. */
    (void)session;
    (void)expected_device_token;
    return 0;
}

/* ============================================================================
 * Swapchain / Presentation Surface (fail-closed in compute/readback DSO)
 * ============================================================================ */

SPL_VK_EXPORT int64_t rt_vulkan_init_headless_present(int64_t w, int64_t h, int64_t vsync) {
    (void)w; (void)h; (void)vsync;
    lock_state();
    set_last_error_locked("headless swapchain presentation not supported by pure-C compute provider");
    unlock_state();
    return 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_init_window_present(int64_t w, int64_t h, int64_t vsync) {
    (void)w; (void)h; (void)vsync;
    lock_state();
    set_last_error_locked("window swapchain presentation not supported by pure-C compute provider");
    unlock_state();
    return 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_init_external_window_present(
    int64_t kind, int64_t display, int64_t window, int64_t w, int64_t h, int64_t vsync
) {
    (void)kind; (void)display; (void)window; (void)w; (void)h; (void)vsync;
    return 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_present_buffer(
    int64_t sc, int64_t buffer, int64_t w, int64_t h, int64_t content_revision
) {
    (void)sc; (void)buffer; (void)w; (void)h; (void)content_revision;
    return 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_present_buffer_regions_raw(
    int64_t sc, int64_t buffer, int64_t w, int64_t h, int64_t content_revision,
    int64_t rects_ptr, int64_t rects_len
) {
    (void)sc; (void)buffer; (void)w; (void)h; (void)content_revision;
    (void)rects_ptr; (void)rects_len;
    return 0;
}

SPL_VK_EXPORT int64_t rt_vulkan_last_present_copy_bytes(int64_t sc) {
    (void)sc;
    return -1;
}

SPL_VK_EXPORT int64_t rt_vulkan_last_present_copy_rects(int64_t sc) {
    (void)sc;
    return -1;
}

SPL_VK_EXPORT int64_t rt_vulkan_destroy_swapchain(int64_t sc) {
    (void)sc;
    return 0;
}

/* ============================================================================
 * Timestamp Query Pool (Zero-SDK Hardware VkQueryPool ABI)
 * ============================================================================ */

static int timestamp_queries_supported_locked(void) {
    if (!g_vk.device || g_vk.selected_device_idx >= g_vk.physical_device_count)
        return 0;
    const PhysicalDeviceRecord *rec = &g_vk.physical_devices[g_vk.selected_device_idx];
    if (rec->compute_timestamp_valid_bits == 0u || rec->props.limits.timestampPeriod <= 0.0f)
        return 0;
    if (!g_vk.dev_api.create_query_pool || !g_vk.dev_api.destroy_query_pool ||
        !g_vk.dev_api.cmd_reset_query_pool || !g_vk.dev_api.cmd_write_timestamp ||
        !g_vk.dev_api.get_query_pool_results)
        return 0;
    return 1;
}

SPL_VK_EXPORT int64_t spl_vk_timestamp_queries_supported(void) {
    lock_state();
    int ok = timestamp_queries_supported_locked();
    unlock_state();
    return ok ? 1 : 0;
}

SPL_VK_EXPORT int64_t spl_vk_timestamp_valid_bits(void) {
    lock_state();
    int64_t bits = 0;
    if (timestamp_queries_supported_locked()) {
        bits = (int64_t)g_vk.physical_devices[g_vk.selected_device_idx].compute_timestamp_valid_bits;
    }
    unlock_state();
    return bits;
}

SPL_VK_EXPORT int64_t spl_vk_timestamp_period_fs(void) {
    lock_state();
    int64_t period_fs = 0;
    if (timestamp_queries_supported_locked()) {
        double ns = (double)g_vk.physical_devices[g_vk.selected_device_idx].props.limits.timestampPeriod;
        double fs = ns * 1000000.0 + 0.5;
        if (fs > 0.0 && fs < (double)INT64_MAX) {
            period_fs = (int64_t)fs;
        }
    }
    unlock_state();
    return period_fs;
}

SPL_VK_EXPORT int64_t spl_vk_create_timestamp_pool(int64_t query_count) {
    if (query_count <= 0 || query_count > 4096) return 0;
    lock_state();
    if (!timestamp_queries_supported_locked()) {
        set_last_error_locked("create_timestamp_pool: Vulkan timestamp queries not supported");
        unlock_state();
        return 0;
    }
    size_t slot = MAX_QUERY_POOLS;
    for (size_t i = 0; i < MAX_QUERY_POOLS; i++) {
        if (g_vk.query_pools[i].handle == 0) { slot = i; break; }
    }
    if (slot == MAX_QUERY_POOLS) {
        set_last_error_locked("create_timestamp_pool: query pool table full");
        unlock_state();
        return 0;
    }
    VkQueryPoolCreateInfo qpci;
    memset(&qpci, 0, sizeof(qpci));
    qpci.sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO;
    qpci.queryType = VK_QUERY_TYPE_TIMESTAMP;
    qpci.queryCount = (uint32_t)query_count;
    VkQueryPool pool = VK_NULL_HANDLE;
    VkResult res = g_vk.dev_api.create_query_pool(g_vk.device, &qpci, NULL, &pool);
    if (res != VK_SUCCESS || pool == VK_NULL_HANDLE) {
        set_last_error_locked("create_timestamp_pool: vkCreateQueryPool failed");
        unlock_state();
        return 0;
    }
    int64_t h = alloc_handle_locked();
    if (h <= 0) {
        g_vk.dev_api.destroy_query_pool(g_vk.device, pool, NULL);
        unlock_state();
        return 0;
    }
    g_vk.query_pools[slot].handle = h;
    g_vk.query_pools[slot].pool = pool;
    g_vk.query_pools[slot].query_count = (uint32_t)query_count;
    unlock_state();
    return h;
}

SPL_VK_EXPORT int64_t spl_vk_destroy_timestamp_pool(int64_t pool_handle) {
    if (pool_handle <= 0) return 0;
    lock_state();
    QueryPoolEntry *qp = find_query_pool_locked(pool_handle);
    if (!qp) {
        unlock_state();
        return 0;
    }
    if (g_vk.device && g_vk.dev_api.destroy_query_pool && qp->pool != VK_NULL_HANDLE) {
        g_vk.dev_api.destroy_query_pool(g_vk.device, qp->pool, NULL);
    }
    memset(qp, 0, sizeof(*qp));
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t spl_vk_cmd_reset_timestamp_pool(
    int64_t cmd_handle, int64_t pool_handle, int64_t first_query, int64_t query_count
) {
    if (cmd_handle <= 0 || pool_handle <= 0 || first_query < 0 || query_count <= 0) return 0;
    lock_state();
    if (!timestamp_queries_supported_locked()) {
        unlock_state();
        return 0;
    }
    CommandEntry *c = find_command_locked(cmd_handle);
    QueryPoolEntry *qp = find_query_pool_locked(pool_handle);
    if (!c || !qp || c->ended ||
        (uint64_t)first_query > qp->query_count ||
        (uint64_t)query_count > qp->query_count - (uint64_t)first_query) {
        unlock_state();
        return 0;
    }
    g_vk.dev_api.cmd_reset_query_pool(c->cmd, qp->pool, (uint32_t)first_query, (uint32_t)query_count);
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t spl_vk_cmd_write_timestamp(
    int64_t cmd_handle, int64_t stage_is_bottom, int64_t pool_handle, int64_t query_index
) {
    if (cmd_handle <= 0 || pool_handle <= 0 || query_index < 0) return 0;
    lock_state();
    if (!timestamp_queries_supported_locked()) {
        unlock_state();
        return 0;
    }
    CommandEntry *c = find_command_locked(cmd_handle);
    QueryPoolEntry *qp = find_query_pool_locked(pool_handle);
    if (!c || !qp || c->ended || (uint64_t)query_index >= qp->query_count) {
        unlock_state();
        return 0;
    }
    VkFlags stage = stage_is_bottom ? VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT : VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT;
    g_vk.dev_api.cmd_write_timestamp(c->cmd, stage, qp->pool, (uint32_t)query_index);
    unlock_state();
    return 1;
}

SPL_VK_EXPORT int64_t spl_vk_read_timestamp_tick(int64_t pool_handle, int64_t query_index) {
    if (pool_handle <= 0 || query_index < 0) return -1;
    lock_state();
    if (!timestamp_queries_supported_locked()) {
        unlock_state();
        return -1;
    }
    QueryPoolEntry *qp = find_query_pool_locked(pool_handle);
    if (!qp || (uint64_t)query_index >= qp->query_count) {
        unlock_state();
        return -1;
    }
    VkDevice dev = g_vk.device;
    VkQueryPool pool = qp->pool;
    PFN_vkGetQueryPoolResults get_fn = g_vk.dev_api.get_query_pool_results;
    unlock_state();

    uint64_t tick = 0;
    VkResult res = get_fn(
        dev, pool, (uint32_t)query_index, 1u,
        sizeof(uint64_t), &tick, (VkDeviceSize)sizeof(uint64_t),
        VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT);
    if (res != VK_SUCCESS) return -1;
    return (int64_t)(tick & 0x7FFFFFFFFFFFFFFFULL);
}
