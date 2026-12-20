#if !defined(_WIN32) && !defined(SIMPLE_LEXICAL_COMPOSE_FREESTANDING)
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#endif

#include "lexical_state_compose.h"

#if defined(SIMPLE_LEXICAL_COMPOSE_FREESTANDING)
static uint64_t compose_now_ns(void) { return 0u; }
#elif defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
static uint64_t compose_now_ns(void) {
    LARGE_INTEGER freq, ctr;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&ctr);
    return (uint64_t)((double)ctr.QuadPart * 1000000000.0 / (double)freq.QuadPart);
}
#else
#include <time.h>
static uint64_t compose_now_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) return 0u;
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
#endif

typedef struct UnpackedState {
    uint8_t quote_kind;
    uint8_t escape_parity;
    uint8_t in_line_comment;
    uint8_t in_block_comment;
    uint8_t pending_quote_byte;
    uint8_t pending_quote_run;
    uint8_t pending_raw_prefix;
    uint8_t pending_identifier;
    uint8_t pending_slash;
    uint8_t after_newline;
} UnpackedState;

static inline uint8_t is_delimiter_u8(uint8_t v) {
    return (v == 40u || v == 41u || v == 91u || v == 93u ||
            v == 123u || v == 125u || v == 44u || v == 58u) ? 1u : 0u;
}

static inline uint8_t is_ident_u8(uint8_t v) {
    return ((v >= 65u && v <= 90u) || (v >= 97u && v <= 122u) ||
            (v >= 48u && v <= 57u) || v == 95u) ? 1u : 0u;
}

static inline uint32_t ctz32_portable(uint32_t x) {
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)__builtin_ctz(x);
#else
    uint32_t n = 0u;
    if ((x & 0x0000FFFFu) == 0u) { n += 16u; x >>= 16; }
    if ((x & 0x000000FFu) == 0u) { n += 8u; x >>= 8; }
    if ((x & 0x0000000Fu) == 0u) { n += 4u; x >>= 4; }
    if ((x & 0x00000003u) == 0u) { n += 2u; x >>= 2; }
    if ((x & 0x00000001u) == 0u) { n += 1u; }
    return n;
#endif
}

static inline uint32_t width_mask_u32(uint32_t len) {
    if (len == 0u) return 0u;
    if (len >= 32u) return UINT32_C(0xFFFFFFFF);
    return (UINT32_C(1) << len) - 1u;
}

static inline void unpack_state(uint32_t packed, UnpackedState *out) {
    out->quote_kind = (uint8_t)((packed >> SIMPLE_LEX_STATE_QUOTE_SHIFT) & 3u);
    out->escape_parity = (uint8_t)((packed & SIMPLE_LEX_STATE_ESCAPE_BIT) ? 1u : 0u);
    out->in_line_comment = (uint8_t)((packed & SIMPLE_LEX_STATE_LINE_COMMENT_BIT) ? 1u : 0u);
    out->in_block_comment = (uint8_t)((packed & SIMPLE_LEX_STATE_BLOCK_COMMENT_BIT) ? 1u : 0u);
    out->pending_raw_prefix = (uint8_t)((packed & SIMPLE_LEX_STATE_RAW_PREFIX_BIT) ? 1u : 0u);
    out->pending_identifier = (uint8_t)((packed & SIMPLE_LEX_STATE_IDENTIFIER_BIT) ? 1u : 0u);
    out->pending_slash = (uint8_t)((packed & SIMPLE_LEX_STATE_SLASH_BIT) ? 1u : 0u);
    out->after_newline = (uint8_t)((packed & SIMPLE_LEX_STATE_AFTER_NEWLINE_BIT) ? 1u : 0u);
    out->pending_quote_run = (uint8_t)((packed >> SIMPLE_LEX_STATE_PQ_RUN_SHIFT) & 3u);
    out->pending_quote_byte = (uint8_t)((packed >> SIMPLE_LEX_STATE_PQ_BYTE_SHIFT) & 0xFFu);
}

static inline uint32_t pack_unpacked(const UnpackedState *s) {
    return simple_lexical_compose_pack_state(
        s->quote_kind,
        s->escape_parity,
        s->in_line_comment,
        s->in_block_comment,
        s->pending_quote_byte,
        s->pending_quote_run,
        s->pending_raw_prefix,
        s->pending_identifier,
        s->pending_slash,
        s->after_newline
    );
}

static int unpacked_state_valid(const UnpackedState *s) {
    uint8_t quote_pending = (s->pending_quote_run > 0u) ? 1u : 0u;
    if (s->quote_kind > 2u) return 0;
    if (s->in_block_comment || s->pending_quote_run > 2u) return 0;
    if (quote_pending != ((s->pending_quote_byte == 34u || s->pending_quote_byte == 39u) ? 1u : 0u)) {
        return 0;
    }
    if (s->pending_quote_run == 0u && s->pending_quote_byte != 0u) return 0;
    if (s->in_line_comment) {
        return s->quote_kind == 0u && !s->escape_parity &&
               !quote_pending && !s->pending_raw_prefix && !s->pending_identifier &&
               !s->pending_slash && !s->after_newline;
    }
    if (s->quote_kind != 0u) {
        return !s->pending_raw_prefix && !s->pending_identifier &&
               !s->pending_slash && !s->after_newline &&
               (!quote_pending || !s->escape_parity);
    }
    if (s->escape_parity) return 0;
    if (s->pending_raw_prefix && !s->pending_identifier) return 0;
    {
        int categories = (quote_pending ? 1 : 0) + (s->pending_identifier ? 1 : 0) +
                         (s->pending_slash ? 1 : 0) + (s->after_newline ? 1 : 0);
        return categories <= 1;
    }
}

/* Exact 22 admitted states matching `lexical_transition_admitted_states_v1()`. */
static const uint32_t ADMITTED_STATES[SIMPLE_LEXICAL_COMPOSE_STATE_COUNT] = {
    /* 0  */ 0u,
    /* 1  */ SIMPLE_LEX_STATE_IDENTIFIER_BIT,
    /* 2  */ SIMPLE_LEX_STATE_IDENTIFIER_BIT | SIMPLE_LEX_STATE_RAW_PREFIX_BIT,
    /* 3  */ SIMPLE_LEX_STATE_SLASH_BIT,
    /* 4  */ SIMPLE_LEX_STATE_AFTER_NEWLINE_BIT,
    /* 5  */ (34u << 16) | (1u << 9),
    /* 6  */ (34u << 16) | (2u << 9),
    /* 7  */ (39u << 16) | (1u << 9),
    /* 8  */ (39u << 16) | (2u << 9),
    /* 9  */ SIMPLE_LEX_STATE_LINE_COMMENT_BIT,
    /* 10 */ 1u,
    /* 11 */ 1u | SIMPLE_LEX_STATE_ESCAPE_BIT,
    /* 12 */ 1u | (34u << 16) | (1u << 9),
    /* 13 */ 1u | (34u << 16) | (2u << 9),
    /* 14 */ 1u | (39u << 16) | (1u << 9),
    /* 15 */ 1u | (39u << 16) | (2u << 9),
    /* 16 */ 2u,
    /* 17 */ 2u | SIMPLE_LEX_STATE_ESCAPE_BIT,
    /* 18 */ 2u | (34u << 16) | (1u << 9),
    /* 19 */ 2u | (34u << 16) | (2u << 9),
    /* 20 */ 2u | (39u << 16) | (1u << 9),
    /* 21 */ 2u | (39u << 16) | (2u << 9)
};

SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_abi_version(void) {
    return (int64_t)SIMPLE_LEXICAL_COMPOSE_ABI_VERSION;
}

SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_state_valid(uint32_t packed_state) {
    if ((packed_state & ~SIMPLE_LEX_STATE_ALL_BITS_MASK) != 0u) return 0;
    UnpackedState s;
    unpack_state(packed_state, &s);
    return unpacked_state_valid(&s) ? 1 : 0;
}

SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_state_id(uint32_t packed_state) {
    for (uint32_t i = 0u; i < SIMPLE_LEXICAL_COMPOSE_STATE_COUNT; ++i) {
        if (ADMITTED_STATES[i] == packed_state) return (int64_t)i;
    }
    return -1;
}

SIMPLE_LEX_COMPOSE_API uint32_t simple_lexical_compose_admitted_state(int64_t state_id) {
    if (state_id < 0 || state_id >= (int64_t)SIMPLE_LEXICAL_COMPOSE_STATE_COUNT) {
        return UINT32_C(0xFFFFFFFF);
    }
    return ADMITTED_STATES[state_id];
}

/* Exact 1:1 scalar block state transition matching `lexical_block_summary_scalar_v1`. */
static inline void compose_block_scalar(
    const uint8_t *p,
    uint32_t len,
    uint32_t in_packed,
    uint32_t file_idx,
    SimpleLexicalComposeBlockV1 *out
) {
    UnpackedState in_s;
    unpack_state(in_packed, &in_s);
    UnpackedState st = in_s;

    uint32_t quote_mask = 0u;
    uint32_t escape_mask = 0u;
    uint32_t comment_mask = 0u;
    uint32_t newline_mask = 0u;
    uint32_t delimiter_mask = 0u;
    uint64_t fallback = 0u;

    if (len > 0u) {
        uint8_t first = p[0];
        if (in_s.pending_quote_run > 0u && first == in_s.pending_quote_byte) {
            uint8_t leading = 0u;
            uint32_t q = 0u;
            while (q < len && p[q] == first && leading < 3u) {
                leading++;
                q++;
            }
            if ((uint8_t)(in_s.pending_quote_run + leading) >= 3u) {
                fallback |= SIMPLE_LEX_FALLBACK_TRIPLE_STRING_V1;
            }
        }
        if (in_s.pending_raw_prefix && (first == 34u || first == 39u)) {
            fallback |= SIMPLE_LEX_FALLBACK_RAW_STRING_V1;
        }
        if (in_s.pending_identifier && first == 123u) {
            fallback |= SIMPLE_LEX_FALLBACK_CUSTOM_BLOCK_V1;
        }
        if (in_s.pending_slash && first == 42u) {
            fallback |= SIMPLE_LEX_FALLBACK_BLOCK_COMMENT_V1;
        }
        if (in_s.after_newline && (first == 32u || first == 9u)) {
            fallback |= SIMPLE_LEX_FALLBACK_INDENTATION_V1;
        }
        st.pending_quote_byte = 0u;
        st.pending_quote_run = 0u;
        st.pending_raw_prefix = 0u;
        st.pending_identifier = 0u;
        st.pending_slash = 0u;
        st.after_newline = 0u;
    }

    for (uint32_t i = 0u; i < len; ++i) {
        uint8_t b = p[i];
        uint32_t bit = UINT32_C(1) << i;
        uint8_t next = (i + 1u < len) ? p[i + 1u] : 0u;
        uint8_t next2 = (i + 2u < len) ? p[i + 2u] : 0u;

        if (b == 10u) {
            newline_mask |= bit;
            if (st.in_line_comment) st.in_line_comment = 0u;
            if (st.quote_kind != 0u) {
                fallback |= SIMPLE_LEX_FALLBACK_MULTILINE_STRING_V1;
            }
            if (st.quote_kind == 0u && i + 1u < len && (next == 32u || next == 9u)) {
                fallback |= SIMPLE_LEX_FALLBACK_INDENTATION_V1;
            }
            st.escape_parity = 0u;
        } else if (st.in_line_comment) {
            comment_mask |= bit;
        } else if (st.quote_kind != 0u) {
            if (b == 92u) {
                escape_mask |= bit;
                st.escape_parity = (uint8_t)(!st.escape_parity);
            } else {
                uint8_t closes = ((st.quote_kind == 1u && b == 39u) ||
                                  (st.quote_kind == 2u && b == 34u)) ? 1u : 0u;
                if (closes && !st.escape_parity) {
                    quote_mask |= bit;
                    st.quote_kind = 0u;
                }
                if (b == 123u) {
                    fallback |= SIMPLE_LEX_FALLBACK_INTERPOLATION_V1;
                }
                st.escape_parity = 0u;
            }
        } else {
            if (b == 35u) {
                comment_mask |= bit;
                st.in_line_comment = 1u;
            } else if (b == 47u && next == 42u) {
                fallback |= SIMPLE_LEX_FALLBACK_BLOCK_COMMENT_V1;
            } else if ((b == 34u || b == 39u) && next == b && next2 == b) {
                fallback |= SIMPLE_LEX_FALLBACK_TRIPLE_STRING_V1;
            } else if (b == 114u && (next == 34u || next == 39u)) {
                fallback |= SIMPLE_LEX_FALLBACK_RAW_STRING_V1;
            } else if (b == 34u || b == 39u) {
                quote_mask |= bit;
                st.quote_kind = (b == 34u) ? 2u : 1u;
                st.escape_parity = 0u;
            } else if (b == 123u && i > 0u && is_ident_u8(p[i - 1u])) {
                fallback |= SIMPLE_LEX_FALLBACK_CUSTOM_BLOCK_V1;
            }
            if (is_delimiter_u8(b)) {
                delimiter_mask |= bit;
            }
        }
    }

    if (len > 0u) {
        uint8_t last = p[len - 1u];
        uint8_t plain_code = (st.quote_kind == 0u && !st.in_line_comment) ? 1u : 0u;
        st.pending_raw_prefix = (plain_code && last == 114u) ? 1u : 0u;
        st.pending_identifier = (plain_code && is_ident_u8(last)) ? 1u : 0u;
        st.pending_slash = (plain_code && last == 47u) ? 1u : 0u;
        st.after_newline = (last == 10u && st.quote_kind == 0u) ? 1u : 0u;
        if (!st.in_line_comment && (last == 34u || last == 39u)) {
            st.pending_quote_byte = last;
            st.pending_quote_run = 1u;
            if (len > 1u && p[len - 2u] == last) {
                st.pending_quote_run = 2u;
            }
        }
    }

    out->in_state_packed = in_packed;
    out->out_state_packed = pack_unpacked(&st);
    out->byte_count = len;
    out->structural_delimiter_mask = delimiter_mask;
    out->quote_mask = quote_mask;
    out->escape_mask = escape_mask;
    out->line_comment_mask = comment_mask;
    out->newline_mask = newline_mask;
    out->fallback_bits = fallback;
    out->canonical_usable = (fallback == 0u) ? 1u : 0u;
    out->file_index = file_idx;
}

/* Returns 1 if fast-skipped via masks, 0 if scalar scan executed. */
static inline int compose_block_with_opt_masks(
    const uint8_t *p,
    uint32_t len,
    uint32_t in_packed,
    uint32_t file_idx,
    const uint32_t *bw,
    SimpleLexicalComposeBlockV1 *out
) {
    if (bw != NULL) {
        uint32_t special =
            bw[SIMPLE_LEX_BLOCK_WORD_SINGLE_QUOTE] |
            bw[SIMPLE_LEX_BLOCK_WORD_DOUBLE_QUOTE] |
            bw[SIMPLE_LEX_BLOCK_WORD_BACKSLASH] |
            bw[SIMPLE_LEX_BLOCK_WORD_HASH] |
            bw[SIMPLE_LEX_BLOCK_WORD_NEWLINE] |
            bw[SIMPLE_LEX_BLOCK_WORD_SLASH] |
            bw[SIMPLE_LEX_BLOCK_WORD_STAR] |
            bw[SIMPLE_LEX_BLOCK_WORD_BRACES];
        if (special == 0u) {
            if (in_packed == 0u) {
                uint32_t out_st = 0u;
                if (len > 0u) {
                    uint8_t last = p[len - 1u];
                    if (last == 114u) out_st |= SIMPLE_LEX_STATE_RAW_PREFIX_BIT;
                    if (is_ident_u8(last)) out_st |= SIMPLE_LEX_STATE_IDENTIFIER_BIT;
                }
                out->in_state_packed = 0u;
                out->out_state_packed = out_st;
                out->byte_count = len;
                out->structural_delimiter_mask = bw[SIMPLE_LEX_BLOCK_WORD_STRUCTURAL_DELIMITERS];
                out->quote_mask = 0u;
                out->escape_mask = 0u;
                out->line_comment_mask = 0u;
                out->newline_mask = 0u;
                out->fallback_bits = 0u;
                out->canonical_usable = 1u;
                out->file_index = file_idx;
                return 1;
            }
            if (in_packed == SIMPLE_LEX_STATE_LINE_COMMENT_BIT) {
                out->in_state_packed = SIMPLE_LEX_STATE_LINE_COMMENT_BIT;
                out->out_state_packed = SIMPLE_LEX_STATE_LINE_COMMENT_BIT;
                out->byte_count = len;
                out->structural_delimiter_mask = 0u;
                out->quote_mask = 0u;
                out->escape_mask = 0u;
                out->line_comment_mask = width_mask_u32(len);
                out->newline_mask = 0u;
                out->fallback_bits = 0u;
                out->canonical_usable = 1u;
                out->file_index = file_idx;
                return 1;
            }
        }
    }
    compose_block_scalar(p, len, in_packed, file_idx, out);
    return 0;
}

SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_block_v1(
    const uint8_t *block_bytes,
    uint32_t block_len,
    uint32_t in_state_packed,
    const uint32_t *opt_block_words_12,
    SimpleLexicalComposeBlockV1 *out_block
) {
    if (!out_block) return SIMPLE_LEXICAL_COMPOSE_INVALID;
    if (block_len > SIMPLE_LEXICAL_COMPOSE_BLOCK_WIDTH) return SIMPLE_LEXICAL_COMPOSE_INVALID;
    if (block_len > 0u && !block_bytes) return SIMPLE_LEXICAL_COMPOSE_INVALID;
    if (!simple_lexical_compose_state_valid(in_state_packed)) return SIMPLE_LEXICAL_COMPOSE_INVALID;
    if (opt_block_words_12 != NULL && opt_block_words_12[SIMPLE_LEX_BLOCK_WORD_BYTE_COUNT] != block_len) {
        return SIMPLE_LEXICAL_COMPOSE_INVALID;
    }
    compose_block_with_opt_masks(block_bytes, block_len, in_state_packed, 0u, opt_block_words_12, out_block);
    return SIMPLE_LEXICAL_COMPOSE_OK;
}

SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_io_v1(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const SimpleLexicalComposeIoV1 *io,
    SimpleLexicalComposeReceiptV1 *out_receipt
) {
    if (!out_receipt) return SIMPLE_LEXICAL_COMPOSE_INVALID;
    out_receipt->status = SIMPLE_LEXICAL_COMPOSE_INVALID;
    out_receipt->total_bytes = 0;
    out_receipt->file_count = 0;
    out_receipt->total_blocks = 0;
    out_receipt->total_structural = 0;
    out_receipt->fast_skipped_blocks = 0;
    out_receipt->scalar_blocks = 0;
    out_receipt->compose_us = 0;
    out_receipt->index_capacity_needed = 0;

    if (!io) return SIMPLE_LEXICAL_COMPOSE_INVALID;
    if (total_bytes > 0u && !source_bytes) return SIMPLE_LEXICAL_COMPOSE_INVALID;
    if (io->file_count > (uint64_t)UINT32_MAX) return SIMPLE_LEXICAL_COMPOSE_INVALID;

    const uint32_t file_count = (uint32_t)io->file_count;
    const uint32_t *file_starts = (const uint32_t *)(uintptr_t)io->file_starts_ptr;
    const uint32_t *file_lengths = (const uint32_t *)(uintptr_t)io->file_lengths_ptr;
    const uint32_t *block_words = (const uint32_t *)(uintptr_t)io->block_words_ptr;
    SimpleLexicalComposeBlockV1 *out_blocks =
        (SimpleLexicalComposeBlockV1 *)(uintptr_t)io->out_blocks_ptr;
    SimpleLexicalComposeFileV1 *out_files =
        (SimpleLexicalComposeFileV1 *)(uintptr_t)io->out_files_ptr;
    int64_t *out_positions = (int64_t *)(uintptr_t)io->out_positions_ptr;
    int64_t *out_kinds = (int64_t *)(uintptr_t)io->out_kinds_ptr;

    if (file_count > 0u && (!file_starts || !file_lengths)) {
        return SIMPLE_LEXICAL_COMPOSE_INVALID;
    }

    uint64_t total_blocks = 0u;
    for (uint32_t f = 0u; f < file_count; ++f) {
        uint64_t s = file_starts[f];
        uint64_t l = file_lengths[f];
        if (s > total_bytes || l > total_bytes - s) {
            return SIMPLE_LEXICAL_COMPOSE_INVALID;
        }
        total_blocks += (l + 31ULL) >> 5ULL;
    }

    if (block_words != NULL && io->block_words_cap < total_blocks * SIMPLE_LEXICAL_COMPOSE_BLOCK_WORDS) {
        return SIMPLE_LEXICAL_COMPOSE_INVALID;
    }
    if (out_blocks != NULL && io->out_blocks_cap < total_blocks) {
        return SIMPLE_LEXICAL_COMPOSE_CAPACITY;
    }
    if (out_files != NULL && io->out_files_cap < (uint64_t)file_count) {
        return SIMPLE_LEXICAL_COMPOSE_CAPACITY;
    }

    const int emit_index = (out_positions != NULL && out_kinds != NULL) ? 1 : 0;
    if ((out_positions != NULL) != (out_kinds != NULL)) {
        return SIMPLE_LEXICAL_COMPOSE_INVALID;
    }

    uint64_t t0 = compose_now_ns();
    uint64_t global_block = 0u;
    uint64_t struct_cursor = 0u;
    uint64_t fast_skipped = 0u;
    uint64_t scalar_count = 0u;
    int index_overflow = 0;

    for (uint32_t f = 0u; f < file_count; ++f) {
        uint32_t start = file_starts[f];
        uint32_t len = file_lengths[f];
        uint32_t f_blocks = (len + 31u) >> 5u;

        uint32_t state = 0u;
        uint64_t file_fallback = 0u;
        uint32_t file_canonical = 1u;
        uint64_t file_struct_start = struct_cursor;
        uint32_t file_struct_count = 0u;

        for (uint32_t lb = 0u; lb < f_blocks; ++lb) {
            uint32_t rel = lb << 5u;
            uint32_t rem = len - rel;
            uint32_t valid = rem >= 32u ? 32u : rem;
            const uint8_t *p = source_bytes + start + rel;
            const uint32_t *bw = block_words ? (block_words + global_block * SIMPLE_LEXICAL_COMPOSE_BLOCK_WORDS) : NULL;

            if (bw != NULL && (bw[SIMPLE_LEX_BLOCK_WORD_BYTE_COUNT] != valid ||
                               bw[SIMPLE_LEX_BLOCK_WORD_FILE_INDEX] != f)) {
                out_receipt->status = SIMPLE_LEXICAL_COMPOSE_INVALID;
                return SIMPLE_LEXICAL_COMPOSE_INVALID;
            }

            SimpleLexicalComposeBlockV1 blk;
            if (compose_block_with_opt_masks(p, valid, state, f, bw, &blk)) {
                fast_skipped++;
            } else {
                scalar_count++;
            }

            if (out_blocks != NULL) {
                out_blocks[global_block] = blk;
            }

            file_fallback |= blk.fallback_bits;
            file_canonical = (file_canonical && blk.canonical_usable && file_fallback == 0u) ? 1u : 0u;
            state = blk.out_state_packed;

            uint32_t dm = blk.structural_delimiter_mask;
            while (dm != 0u) {
                uint32_t bit = ctz32_portable(dm);
                dm &= (dm - 1u);
                if (emit_index) {
                    if (struct_cursor < io->out_index_cap) {
                        out_positions[struct_cursor] = (int64_t)(rel + bit);
                        out_kinds[struct_cursor] = (int64_t)p[bit];
                    } else {
                        index_overflow = 1;
                    }
                }
                struct_cursor++;
                file_struct_count++;
            }

            global_block++;
        }

        if (out_files != NULL) {
            out_files[f].file_index = f;
            out_files[f].byte_count = len;
            out_files[f].block_count = f_blocks;
            out_files[f].out_state_packed = state;
            out_files[f].fallback_bits = file_fallback;
            out_files[f].canonical_usable = file_canonical;
            out_files[f].structural_count = file_struct_count;
            out_files[f].structural_offset_start = file_struct_start;
        }
    }

    uint64_t t1 = compose_now_ns();
    int64_t compose_us = (t1 > t0) ? (int64_t)((t1 - t0) / UINT64_C(1000)) : 0;

    out_receipt->total_bytes = (int64_t)total_bytes;
    out_receipt->file_count = (int64_t)file_count;
    out_receipt->total_blocks = (int64_t)total_blocks;
    out_receipt->total_structural = (int64_t)struct_cursor;
    out_receipt->fast_skipped_blocks = (int64_t)fast_skipped;
    out_receipt->scalar_blocks = (int64_t)scalar_count;
    out_receipt->compose_us = compose_us;
    out_receipt->index_capacity_needed = (int64_t)struct_cursor;
    out_receipt->status = index_overflow ? SIMPLE_LEXICAL_COMPOSE_CAPACITY : SIMPLE_LEXICAL_COMPOSE_OK;
    return out_receipt->status;
}

SIMPLE_LEX_COMPOSE_API int64_t simple_lexical_compose_batch_v1(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    const uint32_t *opt_block_words,
    SimpleLexicalComposeBlockV1 *opt_out_blocks,
    SimpleLexicalComposeReceiptV1 *out_receipt
) {
    uint64_t total_blocks = 0u;
    if (file_count > 0u && file_starts && file_lengths) {
        for (uint32_t f = 0u; f < file_count; ++f) {
            total_blocks += ((uint64_t)file_lengths[f] + 31ULL) >> 5ULL;
        }
    }
    SimpleLexicalComposeIoV1 io;
    io.file_starts_ptr = (uint64_t)(uintptr_t)file_starts;
    io.file_lengths_ptr = (uint64_t)(uintptr_t)file_lengths;
    io.file_count = (uint64_t)file_count;
    io.block_words_ptr = (uint64_t)(uintptr_t)opt_block_words;
    io.block_words_cap = opt_block_words ? (total_blocks * SIMPLE_LEXICAL_COMPOSE_BLOCK_WORDS) : 0u;
    io.out_blocks_ptr = (uint64_t)(uintptr_t)opt_out_blocks;
    io.out_blocks_cap = opt_out_blocks ? total_blocks : 0u;
    io.out_files_ptr = 0u;
    io.out_files_cap = 0u;
    io.out_positions_ptr = 0u;
    io.out_kinds_ptr = 0u;
    io.out_index_cap = 0u;
    return simple_lexical_compose_io_v1(source_bytes, total_bytes, &io, out_receipt);
}
