#ifndef SIMPLE_GPU_LEXICAL_PROVIDER_V1_H
#define SIMPLE_GPU_LEXICAL_PROVIDER_V1_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SIMPLE_GPU_LEXICAL_ABI_VERSION 1u
#define LEXICAL_GPU_BLOCK_WIDTH_V1 32u
#define LEXICAL_GPU_BLOCK_WORDS_V1 12u

enum {
    SIMPLE_GPU_LEXICAL_STATUS_OK = 0,
    SIMPLE_GPU_LEXICAL_STATUS_UNAVAILABLE = -1,
    SIMPLE_GPU_LEXICAL_STATUS_BYPASSED = -2,
    SIMPLE_GPU_LEXICAL_STATUS_INVALID = -3,
    SIMPLE_GPU_LEXICAL_STATUS_FAILED = -6
};

/* Per-32-byte-block output word indices (12 uint32_t words per block). */
enum {
    LEX_GPU_WORD_BYTE_COUNT = 0,
    LEX_GPU_WORD_SINGLE_QUOTE = 1,
    LEX_GPU_WORD_DOUBLE_QUOTE = 2,
    LEX_GPU_WORD_BACKSLASH = 3,
    LEX_GPU_WORD_HASH = 4,
    LEX_GPU_WORD_NEWLINE = 5,
    LEX_GPU_WORD_SLASH = 6,
    LEX_GPU_WORD_STAR = 7,
    LEX_GPU_WORD_BRACES = 8,
    LEX_GPU_WORD_STRUCTURAL_DELIMITERS = 9,
    LEX_GPU_WORD_STRUCTURAL_COUNT = 10,
    LEX_GPU_WORD_FILE_INDEX = 11
};

/* All int64_t fields for direct Simple WFFI rt_ptr_read_i64 access (88 bytes). */
typedef struct SimpleGpuLexicalReceiptV1 {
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
} SimpleGpuLexicalReceiptV1;

int64_t simple_gpu_lexical_init(void);
int64_t simple_gpu_lexical_shutdown(void);
int64_t simple_gpu_lexical_is_available(void);
int64_t simple_gpu_lexical_set_force_unavailable(int64_t force);
int64_t simple_gpu_lexical_device_name(char *out_buf, int64_t cap, int64_t *out_len);
const char *simple_gpu_lexical_last_error(void);

int64_t simple_gpu_lexical_scan_batch(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    uint32_t *out_blocks,
    uint64_t out_blocks_cap_words,
    SimpleGpuLexicalReceiptV1 *out_receipt
);

/* C scalar CPU baseline for apples-to-apples crossover profiling. */
int64_t simple_cpu_lexical_scan_batch_c(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    uint32_t *out_blocks,
    uint64_t out_blocks_cap_words,
    SimpleGpuLexicalReceiptV1 *out_receipt
);

#ifdef __cplusplus
}
#endif
#endif
