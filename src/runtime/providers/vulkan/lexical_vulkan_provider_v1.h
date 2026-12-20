#ifndef SIMPLE_VULKAN_LEXICAL_PROVIDER_V1_H
#define SIMPLE_VULKAN_LEXICAL_PROVIDER_V1_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SIMPLE_VULKAN_LEXICAL_ABI_VERSION 1u
#define LEXICAL_VULKAN_BLOCK_WIDTH_V1 32u
#define LEXICAL_VULKAN_BLOCK_WORDS_V1 12u

enum {
    SIMPLE_VULKAN_LEXICAL_STATUS_OK = 0,
    SIMPLE_VULKAN_LEXICAL_STATUS_UNAVAILABLE = -1,
    SIMPLE_VULKAN_LEXICAL_STATUS_BYPASSED = -2,
    SIMPLE_VULKAN_LEXICAL_STATUS_INVALID = -3,
    SIMPLE_VULKAN_LEXICAL_STATUS_FAILED = -6
};

enum {
    SIMPLE_VULKAN_VARIANT_WAVE32 = 1,
    SIMPLE_VULKAN_VARIANT_WAVE64 = 2,
    SIMPLE_VULKAN_VARIANT_PORTABLE = 3
};

enum {
    SIMPLE_VULKAN_TRANSFER_REBAR_DIRECT = 1,
    SIMPLE_VULKAN_TRANSFER_STAGED_COPY = 2
};

/* Per-32-byte-block output word indices (12 uint32_t words per block,
 * matching lexical_gpu_provider_v1.h identically). */
enum {
    LEX_VK_WORD_BYTE_COUNT = 0,
    LEX_VK_WORD_SINGLE_QUOTE = 1,
    LEX_VK_WORD_DOUBLE_QUOTE = 2,
    LEX_VK_WORD_BACKSLASH = 3,
    LEX_VK_WORD_HASH = 4,
    LEX_VK_WORD_NEWLINE = 5,
    LEX_VK_WORD_SLASH = 6,
    LEX_VK_WORD_STAR = 7,
    LEX_VK_WORD_BRACES = 8,
    LEX_VK_WORD_STRUCTURAL_DELIMITERS = 9,
    LEX_VK_WORD_STRUCTURAL_COUNT = 10,
    LEX_VK_WORD_FILE_INDEX = 11
};

/* Pure hardware plan output from simple_vulkan_lexical_select_plan. */
typedef struct SimpleVulkanLexicalPlanV1 {
    uint32_t variant_id;
    uint32_t required_subgroup_size;
    uint32_t use_rebar_direct;
} SimpleVulkanLexicalPlanV1;

/* First 11 int64_t fields (88 bytes) match SimpleGpuLexicalReceiptV1 identically;
 * extended Vulkan metadata follows at offsets 88..263 (total 264 bytes). */
typedef struct SimpleVulkanLexicalReceiptV1 {
    int64_t status;
    int64_t total_bytes;
    int64_t file_count;
    int64_t total_blocks;
    int64_t total_structural;
    int64_t h2d_us;
    int64_t kernel_us;
    int64_t d2h_us;
    int64_t sync_us;
    int64_t total_us;
    int64_t warm_reuse;
    int64_t vendor_id;
    int64_t driver_id;
    int64_t subgroup_size;
    int64_t variant_id;
    int64_t transfer_mode;
    int64_t device_index;
    char device_name[128];
} SimpleVulkanLexicalReceiptV1;

int64_t simple_vulkan_lexical_init(void);
int64_t simple_vulkan_lexical_shutdown(void);
int64_t simple_vulkan_lexical_is_available(void);
int64_t simple_vulkan_lexical_set_force_unavailable(int64_t force);
int64_t simple_vulkan_lexical_set_device_index(int64_t device_index);
int64_t simple_vulkan_lexical_device_name(char *out_buf, int64_t cap, int64_t *out_len);
const char *simple_vulkan_lexical_last_error(void);

SimpleVulkanLexicalPlanV1 simple_vulkan_lexical_select_plan(
    uint32_t vendor_id,
    uint32_t min_sg,
    uint32_t max_sg,
    uint32_t sg_size,
    uint32_t has_sg_ctrl,
    uint64_t rebar_bytes
);

int64_t simple_vulkan_lexical_select_plan_into(
    uint32_t vendor_id,
    uint32_t min_sg,
    uint32_t max_sg,
    uint32_t sg_size,
    uint32_t has_sg_ctrl,
    uint64_t rebar_bytes,
    SimpleVulkanLexicalPlanV1 *out_plan
);

int64_t simple_vulkan_lexical_scan_batch(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    uint32_t *out_blocks,
    uint64_t out_blocks_cap_words,
    SimpleVulkanLexicalReceiptV1 *out_receipt
);

/* C scalar CPU baseline for apples-to-apples crossover profiling. */
int64_t simple_vulkan_cpu_lexical_scan_batch_c(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    uint32_t *out_blocks,
    uint64_t out_blocks_cap_words,
    SimpleVulkanLexicalReceiptV1 *out_receipt
);

#ifdef __cplusplus
}
#endif
#endif
