#ifndef SIMPLE_DIRECTX_LEXICAL_PROVIDER_V1_H
#define SIMPLE_DIRECTX_LEXICAL_PROVIDER_V1_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(_WIN32)
#  if defined(SIMPLE_DIRECTX_LEXICAL_BUILDING_DLL)
#    define SPL_DX_LEX_API __declspec(dllexport)
#  else
#    define SPL_DX_LEX_API
#  endif
#else
#  define SPL_DX_LEX_API
#endif

#define SIMPLE_DIRECTX_LEXICAL_ABI_VERSION 1u
#define LEXICAL_DIRECTX_BLOCK_WIDTH_V1 32u
#define LEXICAL_DIRECTX_BLOCK_WORDS_V1 12u

enum {
    SIMPLE_DIRECTX_LEXICAL_STATUS_OK = 0,
    SIMPLE_DIRECTX_LEXICAL_STATUS_UNAVAILABLE = -1,
    SIMPLE_DIRECTX_LEXICAL_STATUS_BYPASSED = -2,
    SIMPLE_DIRECTX_LEXICAL_STATUS_INVALID = -3,
    SIMPLE_DIRECTX_LEXICAL_STATUS_FAILED = -6
};

typedef struct SimpleDirectXLexicalReceiptV1 {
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
    int64_t device_id;
    int64_t feature_level;
    int64_t device_index;
    char device_name[128];
} SimpleDirectXLexicalReceiptV1;

SPL_DX_LEX_API int64_t simple_directx_lexical_init(void);
SPL_DX_LEX_API int64_t simple_directx_lexical_shutdown(void);
SPL_DX_LEX_API int64_t simple_directx_lexical_is_available(void);
SPL_DX_LEX_API int64_t simple_directx_lexical_set_force_unavailable(int64_t force);
SPL_DX_LEX_API int64_t simple_directx_lexical_set_device_index(int64_t device_index);
SPL_DX_LEX_API int64_t simple_directx_lexical_device_name(char *out_buf, int64_t cap, int64_t *out_len);
SPL_DX_LEX_API const char *simple_directx_lexical_last_error(void);

SPL_DX_LEX_API int64_t simple_directx_lexical_scan_batch(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    uint32_t *out_blocks,
    uint64_t out_blocks_cap_words,
    SimpleDirectXLexicalReceiptV1 *out_receipt
);

#ifdef __cplusplus
}
#endif

#endif /* SIMPLE_DIRECTX_LEXICAL_PROVIDER_V1_H */
