#ifndef SIMPLE_LEXICAL_STATE_COMPOSE_V1_H
#define SIMPLE_LEXICAL_STATE_COMPOSE_V1_H

/* Freestanding / zero-ctor C11 22-state lexical prefix composition and
 * StructuralIndex emission provider (`simple_lexical_compose_v1`).
 *
 * Matches `src/lib/nogc_async_mut/structural/parse/lexical_block_summary_v1.spl`
 * and `lexical_transition_table_v1.spl` bit-for-bit across all 22 admitted states.
 * Consumes optional 12-word/block candidate masks (`LEX_GPU_WORD_*` layout from
 * `lexical_gpu_provider_v1.h`, shared across CUDA, Vulkan, and CPU SIMD) or
 * runs scalar state composition directly when `block_words == NULL`. */

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

#ifndef SIMPLE_LEX_COMPOSE_API
#ifdef _WIN32
#define SIMPLE_LEX_COMPOSE_API __declspec(dllexport)
#elif defined(__GNUC__) || defined(__clang__)
#define SIMPLE_LEX_COMPOSE_API __attribute__((visibility("default")))
#else
#define SIMPLE_LEX_COMPOSE_API
#endif
#endif

#define SIMPLE_LEXICAL_COMPOSE_ABI_VERSION 1u
#define SIMPLE_LEXICAL_COMPOSE_BLOCK_WIDTH 32u
#define SIMPLE_LEXICAL_COMPOSE_BLOCK_WORDS 12u
#define SIMPLE_LEXICAL_COMPOSE_STATE_COUNT 22u

enum {
    SIMPLE_LEXICAL_COMPOSE_OK = 0,
    SIMPLE_LEXICAL_COMPOSE_INVALID = -3,
    SIMPLE_LEXICAL_COMPOSE_CAPACITY = -4
};

/* Exact fallback bit constants matching `lexical_block_summary_v1.spl`. */
#define SIMPLE_LEX_FALLBACK_RAW_STRING_V1       UINT64_C(1)
#define SIMPLE_LEX_FALLBACK_TRIPLE_STRING_V1    UINT64_C(2)
#define SIMPLE_LEX_FALLBACK_INTERPOLATION_V1    UINT64_C(4)
#define SIMPLE_LEX_FALLBACK_CUSTOM_BLOCK_V1     UINT64_C(8)
#define SIMPLE_LEX_FALLBACK_INDENTATION_V1      UINT64_C(16)
#define SIMPLE_LEX_FALLBACK_BLOCK_COMMENT_V1    UINT64_C(32)
#define SIMPLE_LEX_FALLBACK_MULTILINE_STRING_V1 UINT64_C(64)

/* 12-word/block candidate mask layout matching `LEX_GPU_WORD_*`. */
enum {
    SIMPLE_LEX_BLOCK_WORD_BYTE_COUNT = 0,
    SIMPLE_LEX_BLOCK_WORD_SINGLE_QUOTE = 1,
    SIMPLE_LEX_BLOCK_WORD_DOUBLE_QUOTE = 2,
    SIMPLE_LEX_BLOCK_WORD_BACKSLASH = 3,
    SIMPLE_LEX_BLOCK_WORD_HASH = 4,
    SIMPLE_LEX_BLOCK_WORD_NEWLINE = 5,
    SIMPLE_LEX_BLOCK_WORD_SLASH = 6,
    SIMPLE_LEX_BLOCK_WORD_STAR = 7,
    SIMPLE_LEX_BLOCK_WORD_BRACES = 8,
    SIMPLE_LEX_BLOCK_WORD_STRUCTURAL_DELIMITERS = 9,
    SIMPLE_LEX_BLOCK_WORD_STRUCTURAL_COUNT = 10,
    SIMPLE_LEX_BLOCK_WORD_FILE_INDEX = 11
};

/* Packed 10-field LexicalBlockStateV1 bit layout inside uint32_t (0 == initial):
 *   bits  0..1  : quote_kind (0=None, 1=Single, 2=Double)
 *   bit   2     : escape_parity
 *   bit   3     : in_line_comment
 *   bit   4     : in_block_comment
 *   bit   5     : pending_raw_prefix
 *   bit   6     : pending_identifier
 *   bit   7     : pending_slash
 *   bit   8     : after_newline
 *   bits  9..10 : pending_quote_run (0..2)
 *   bits 16..23 : pending_quote_byte (0, 34='"', 39='\'')
 */
#define SIMPLE_LEX_STATE_QUOTE_SHIFT         0u
#define SIMPLE_LEX_STATE_QUOTE_MASK          UINT32_C(0x3)
#define SIMPLE_LEX_STATE_ESCAPE_BIT          (UINT32_C(1) << 2)
#define SIMPLE_LEX_STATE_LINE_COMMENT_BIT    (UINT32_C(1) << 3)
#define SIMPLE_LEX_STATE_BLOCK_COMMENT_BIT   (UINT32_C(1) << 4)
#define SIMPLE_LEX_STATE_RAW_PREFIX_BIT      (UINT32_C(1) << 5)
#define SIMPLE_LEX_STATE_IDENTIFIER_BIT      (UINT32_C(1) << 6)
#define SIMPLE_LEX_STATE_SLASH_BIT           (UINT32_C(1) << 7)
#define SIMPLE_LEX_STATE_AFTER_NEWLINE_BIT   (UINT32_C(1) << 8)
#define SIMPLE_LEX_STATE_PQ_RUN_SHIFT        9u
#define SIMPLE_LEX_STATE_PQ_RUN_MASK         (UINT32_C(0x3) << 9)
#define SIMPLE_LEX_STATE_PQ_BYTE_SHIFT       16u
#define SIMPLE_LEX_STATE_PQ_BYTE_MASK        (UINT32_C(0xFF) << 16)
#define SIMPLE_LEX_STATE_ALL_BITS_MASK       (UINT32_C(0x00FF07FF))

static inline uint32_t simple_lexical_compose_pack_state(
    uint8_t quote_kind,
    uint8_t escape_parity,
    uint8_t in_line_comment,
    uint8_t in_block_comment,
    uint8_t pending_quote_byte,
    uint8_t pending_quote_run,
    uint8_t pending_raw_prefix,
    uint8_t pending_identifier,
    uint8_t pending_slash,
    uint8_t after_newline
) {
    return ((uint32_t)(quote_kind & 3u) << SIMPLE_LEX_STATE_QUOTE_SHIFT) |
           ((escape_parity ? UINT32_C(1) : UINT32_C(0)) << 2) |
           ((in_line_comment ? UINT32_C(1) : UINT32_C(0)) << 3) |
           ((in_block_comment ? UINT32_C(1) : UINT32_C(0)) << 4) |
           ((pending_raw_prefix ? UINT32_C(1) : UINT32_C(0)) << 5) |
           ((pending_identifier ? UINT32_C(1) : UINT32_C(0)) << 6) |
           ((pending_slash ? UINT32_C(1) : UINT32_C(0)) << 7) |
           ((after_newline ? UINT32_C(1) : UINT32_C(0)) << 8) |
           ((uint32_t)(pending_quote_run & 3u) << SIMPLE_LEX_STATE_PQ_RUN_SHIFT) |
           ((uint32_t)pending_quote_byte << SIMPLE_LEX_STATE_PQ_BYTE_SHIFT);
}

/* 48-byte packed per-block composition record (12 uint32_t words, zero padding). */
typedef struct SimpleLexicalComposeBlockV1 {
    uint32_t in_state_packed;
    uint32_t out_state_packed;
    uint32_t byte_count;
    uint32_t structural_delimiter_mask;
    uint32_t quote_mask;
    uint32_t escape_mask;
    uint32_t line_comment_mask;
    uint32_t newline_mask;
    uint64_t fallback_bits;
    uint32_t canonical_usable;
    uint32_t file_index;
} SimpleLexicalComposeBlockV1;

/* 40-byte packed per-file composition summary (zero padding). */
typedef struct SimpleLexicalComposeFileV1 {
    uint32_t file_index;
    uint32_t byte_count;
    uint32_t block_count;
    uint32_t out_state_packed;
    uint64_t fallback_bits;
    uint32_t canonical_usable;
    uint32_t structural_count;
    uint64_t structural_offset_start;
} SimpleLexicalComposeFileV1;

/* 96-byte WFFI-friendly I/O descriptor (all uint64_t fields for <=8 arg calls). */
typedef struct SimpleLexicalComposeIoV1 {
    uint64_t file_starts_ptr;
    uint64_t file_lengths_ptr;
    uint64_t file_count;
    uint64_t block_words_ptr;
    uint64_t block_words_cap;
    uint64_t out_blocks_ptr;
    uint64_t out_blocks_cap;
    uint64_t out_files_ptr;
    uint64_t out_files_cap;
    uint64_t out_positions_ptr;
    uint64_t out_kinds_ptr;
    uint64_t out_index_cap;
} SimpleLexicalComposeIoV1;

/* 72-byte receipt (all int64_t fields for direct rt_ptr_read_i64 access). */
typedef struct SimpleLexicalComposeReceiptV1 {
    int64_t status;
    int64_t total_bytes;
    int64_t file_count;
    int64_t total_blocks;
    int64_t total_structural;
    int64_t fast_skipped_blocks;
    int64_t scalar_blocks;
    int64_t compose_us;
    int64_t index_capacity_needed;
} SimpleLexicalComposeReceiptV1;

SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_abi_version(void);
SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_state_valid(uint32_t packed_state);
SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_state_id(uint32_t packed_state);
SIMPLE_LEX_COMPOSE_API uint32_t simple_lexical_compose_admitted_state(int64_t state_id);

SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_block_v1(
    const uint8_t *block_bytes,
    uint32_t block_len,
    uint32_t in_state_packed,
    const uint32_t *opt_block_words_12,
    SimpleLexicalComposeBlockV1 *out_block
);

SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_io_v1(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const SimpleLexicalComposeIoV1 *io,
    SimpleLexicalComposeReceiptV1 *out_receipt
);

SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_batch_v1(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    const uint32_t *opt_block_words,
    SimpleLexicalComposeBlockV1 *opt_out_blocks,
    SimpleLexicalComposeReceiptV1 *out_receipt
);

#ifdef __cplusplus
}
#endif
#endif /* SIMPLE_LEXICAL_STATE_COMPOSE_V1_H */
