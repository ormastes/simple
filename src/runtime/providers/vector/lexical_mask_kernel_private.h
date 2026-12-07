#ifndef SIMPLE_LEXICAL_MASK_KERNEL_PRIVATE_H
#define SIMPLE_LEXICAL_MASK_KERNEL_PRIVATE_H
/* Freestanding C11 lexical candidate classification kernel contract.
 * Matches Simple's published 9 lexical candidate classes (LEX_CAND_*_V1) in
 * src/lib/nogc_async_mut/structural/parse/lexical_candidate_resolution_v1.spl.
 *
 * Strictly freestanding: uses only <stdint.h> and <stddef.h>, zero libc
 * headers, zero TLS, zero static constructors. */
#include <stdint.h>
#include <stddef.h>

#define SIMPLE_LEX_BLOCK_WIDTH 32u
#define SIMPLE_LEX_SMALL_INPUT_MIN 64u

#define SIMPLE_LEX_CAND_SINGLE_QUOTE 1u
#define SIMPLE_LEX_CAND_DOUBLE_QUOTE 2u
#define SIMPLE_LEX_CAND_BACKSLASH 4u
#define SIMPLE_LEX_CAND_HASH 8u
#define SIMPLE_LEX_CAND_NEWLINE 16u
#define SIMPLE_LEX_CAND_SLASH 32u
#define SIMPLE_LEX_CAND_STAR 64u
#define SIMPLE_LEX_CAND_BRACES 128u
#define SIMPLE_LEX_CAND_STRUCTURAL 256u

enum simple_lexical_provider_id {
    SIMPLE_LEX_PROVIDER_SCALAR = 0,
    SIMPLE_LEX_PROVIDER_SSE2 = 1,
    SIMPLE_LEX_PROVIDER_AVX2 = 2,
    SIMPLE_LEX_PROVIDER_AVX512 = 3,
    SIMPLE_LEX_PROVIDER_NEON = 4,
    SIMPLE_LEX_PROVIDER_RVV = 5
};

/* Fixed 40-byte wire layout per up-to-32-byte block.
 * For tail blocks with byte_count in 1..31, bits [byte_count..31] of every
 * mask field MUST be zero. */
typedef struct SimpleLexicalBlockMasksV1 {
    uint32_t single_quote;
    uint32_t double_quote;
    uint32_t backslash;
    uint32_t hash;
    uint32_t newline;
    uint32_t slash;
    uint32_t star;
    uint32_t braces;
    uint32_t structural_delimiters;
    uint32_t byte_count;
} SimpleLexicalBlockMasksV1;

static inline size_t simple_lexical_block_count(size_t len) {
    return (len == 0u) ? 0u : ((len - 1u) >> 5) + 1u;
}

int simple_lexical_classify_scalar(
    const uint8_t *bytes,
    size_t len,
    SimpleLexicalBlockMasksV1 *out_blocks,
    size_t out_blocks_cap);

int simple_lexical_classify_kernel(
    const uint8_t *bytes,
    size_t len,
    SimpleLexicalBlockMasksV1 *out_blocks,
    size_t out_blocks_cap);

int simple_lexical_kernel_provider_id(void);

#endif /* SIMPLE_LEXICAL_MASK_KERNEL_PRIVATE_H */
