/*
 * Simple Runtime — Font rendering subsystem (stb_truetype + OpenType fvar/avar/gvar backend)
 *
 * Uses the vendored stb_truetype.h copy in this directory, augmented with
 * bounds-checked OpenType TrueType variation instancing (fvar/avar/gvar + IUP +
 * phantom-point horizontal metric deltas) for variable-weight faces such as
 * NotoSansSC[wght].ttf.
 * See THIRD_PARTY_NOTICES.md for redistribution details.
 * Build: cc -c -fPIC -O2 -std=gnu11 -I. -lm runtime_font.c -o runtime_font.o
 */

#define STBTT_STATIC
#define STB_TRUETYPE_IMPLEMENTATION
#include "runtime_crt_file.h"
#include "stb_truetype.h"

#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <math.h>
#include <limits.h>
#include <string.h>

/* ================================================================
 * Wrapper structs
 * ================================================================ */

#define RT_FONT_MAX_BYTES   (256LL * 1024LL * 1024LL)
#define FONT_VAR_MAX_AXES   16
#define FONT_VAR_MAX_POINTS 32768
#define FONT_VAR_MAX_COMPS  256
#define FONT_VAR_MAX_VERTS  (FONT_VAR_MAX_POINTS * 4)
#define FONT_VAR_MIN_F32_I32 (-1048576.0f)
#define FONT_VAR_MAX_F32_I32 1048576.0f

typedef struct {
    stbtt_fontinfo info;
    unsigned char* file_data;
    size_t file_size;
    int font_offset;
    int axis_count;
    int has_active_variation;
    float norm_coords[FONT_VAR_MAX_AXES];
    uint32_t gvar_off;
    uint32_t gvar_len;
} FontData;

typedef struct {
    unsigned char* data;
    int w, h;
    int xoff, yoff;
} BitmapData;

/* ================================================================
 * Big-endian SFNT readers & OpenType fvar/avar/gvar helpers
 * (All internal helpers use font_var_* prefix — zero new rt_* ABI symbols.)
 * ================================================================ */

static uint16_t font_var_u16(const unsigned char* p) {
    return (uint16_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}

static int16_t font_var_i16(const unsigned char* p) {
    return (int16_t)font_var_u16(p);
}

static uint32_t font_var_u32(const unsigned char* p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8)  | (uint32_t)p[3];
}

static int32_t font_var_i32(const unsigned char* p) {
    return (int32_t)font_var_u32(p);
}

static uint32_t font_var_tag4(char a, char b, char c, char d) {
    return ((uint32_t)(unsigned char)a << 24) |
           ((uint32_t)(unsigned char)b << 16) |
           ((uint32_t)(unsigned char)c << 8)  |
           (uint32_t)(unsigned char)d;
}

static int font_var_find_table(const FontData* font, uint32_t tag,
                               uint32_t* out_off, uint32_t* out_len) {
    if (!font || !font->file_data || font->font_offset < 0) return 0;
    size_t base = (size_t)font->font_offset;
    if (base + 12 > font->file_size) return 0;
    uint16_t num_tables = font_var_u16(font->file_data + base + 4);
    if (base + 12 + (size_t)num_tables * 16 > font->file_size) return 0;
    for (uint16_t i = 0; i < num_tables; i++) {
        const unsigned char* rec = font->file_data + base + 12 + (size_t)i * 16;
        if (font_var_u32(rec) == tag) {
            uint32_t off = font_var_u32(rec + 8);
            uint32_t len = font_var_u32(rec + 12);
            if ((size_t)off <= font->file_size && (size_t)len <= font->file_size - (size_t)off) {
                *out_off = off;
                *out_len = len;
                return 1;
            }
            return 0;
        }
    }
    return 0;
}

static int font_var_get_glyf_offset(const FontData* font, int glyph_index) {
    if (!font || !font->file_data || !font->info.glyf || font->info.cff.size != 0) return -1;
    if (glyph_index < 0 || glyph_index >= font->info.numGlyphs) return -1;
    size_t loca_off = (size_t)font->info.loca;
    size_t glyf_off = (size_t)font->info.glyf;
    if (loca_off > font->file_size || glyf_off > font->file_size) return -1;
    size_t g1 = 0, g2 = 0;
    if (font->info.indexToLocFormat == 0) {
        size_t pos = (size_t)glyph_index * 2u;
        if (pos + 4u > font->file_size - loca_off) return -1;
        g1 = (size_t)font_var_u16(font->file_data + loca_off + pos) * 2u;
        g2 = (size_t)font_var_u16(font->file_data + loca_off + pos + 2u) * 2u;
    } else if (font->info.indexToLocFormat == 1) {
        size_t pos = (size_t)glyph_index * 4u;
        if (pos + 8u > font->file_size - loca_off) return -1;
        g1 = (size_t)font_var_u32(font->file_data + loca_off + pos);
        g2 = (size_t)font_var_u32(font->file_data + loca_off + pos + 4u);
    } else {
        return -1;
    }
    if (g1 >= g2 || g2 > font->file_size - glyf_off) return -1;
    size_t abs_off = glyf_off + g1;
    if (abs_off > (size_t)INT_MAX) return -1;
    return (int)abs_off;
}

/* Parse optional fragment suffix on path when literal path does not exist:
 *   "path/to/NotoSansSC[wght].ttf#wght=700"
 *   "path/to/NotoSansSC[wght].ttf;axes=wght=400,wdth=100"
 *   "path/to/NotoSansSC[wght].ttf@wght=900"
 *   "path/to/NotoSansCJK.ttc#1" or "path/to/font.ttc#1;wght=700"
 */
static void font_var_parse_fragment(const char* frag, int* io_ttc_index,
                                    uint32_t* out_tags, float* out_vals,
                                    int* io_axis_count) {
    if (!frag) return;
    const char* p = frag;
    while (*p) {
        while (*p == '#' || *p == ';' || *p == '@' || *p == ',' || *p == '&' || *p == ' ') p++;
        if (!*p) break;
        if (strncmp(p, "axes=", 5) == 0) {
            p += 5;
            continue;
        }
        const char* sep = p;
        const char* eq = NULL;
        while (*sep && *sep != ',' && *sep != ';' && *sep != '&' && *sep != '#') {
            if (*sep == '=' && !eq) eq = sep;
            sep++;
        }
        if (!eq) {
            /* Pure integer token -> TTC face index (e.g. "#1"). */
            char* endp = NULL;
            long idx = strtol(p, &endp, 10);
            if (endp == sep && idx >= 0 && idx <= 65535) {
                *io_ttc_index = (int)idx;
            }
        } else {
            size_t tag_len = (size_t)(eq - p);
            if (tag_len >= 1 && tag_len <= 4 && *io_axis_count < FONT_VAR_MAX_AXES) {
                char tag_buf[4] = { ' ', ' ', ' ', ' ' };
                for (size_t k = 0; k < tag_len; k++) tag_buf[k] = p[k];
                char* endp = NULL;
                float val = strtof(eq + 1, &endp);
                if (endp > eq + 1 && isfinite(val)) {
                    int slot = -1;
                    uint32_t t = font_var_tag4(tag_buf[0], tag_buf[1], tag_buf[2], tag_buf[3]);
                    for (int existing = 0; existing < *io_axis_count; existing++) {
                        if (out_tags[existing] == t) { slot = existing; break; }
                    }
                    if (slot >= 0) {
                        out_vals[slot] = val;
                    } else {
                        out_tags[*io_axis_count] = t;
                        out_vals[*io_axis_count] = val;
                        (*io_axis_count)++;
                    }
                }
            }
        }
        p = sep;
    }
}

static void font_var_setup_axes(FontData* font, const uint32_t* req_tags,
                                const float* req_vals, int req_count) {
    font->axis_count = 0;
    font->has_active_variation = 0;
    font->gvar_off = 0;
    font->gvar_len = 0;
    for (int i = 0; i < FONT_VAR_MAX_AXES; i++) font->norm_coords[i] = 0.0f;

    if (req_count <= 0) return;
    if (!font->info.glyf || font->info.cff.size != 0) return;

    uint32_t fvar_off = 0, fvar_len = 0;
    uint32_t gvar_off = 0, gvar_len = 0;
    if (!font_var_find_table(font, font_var_tag4('f', 'v', 'a', 'r'), &fvar_off, &fvar_len)) return;
    if (!font_var_find_table(font, font_var_tag4('g', 'v', 'a', 'r'), &gvar_off, &gvar_len)) return;
    if (fvar_len < 16 || gvar_len < 20) return;

    const unsigned char* fv = font->file_data + fvar_off;
    uint16_t major = font_var_u16(fv);
    uint16_t axes_off = font_var_u16(fv + 4);
    uint16_t axis_cnt = font_var_u16(fv + 8);
    uint16_t axis_sz  = font_var_u16(fv + 10);
    if (major != 1 || axis_cnt == 0 || axis_cnt > FONT_VAR_MAX_AXES || axis_sz < 20) return;
    if ((size_t)axes_off + (size_t)axis_cnt * (size_t)axis_sz > fvar_len) return;

    const unsigned char* gv = font->file_data + gvar_off;
    if (font_var_u16(gv) != 1 || font_var_u16(gv + 4) != axis_cnt) return;

    font->axis_count = (int)axis_cnt;
    font->gvar_off = gvar_off;
    font->gvar_len = gvar_len;

    for (uint16_t a = 0; a < axis_cnt; a++) {
        const unsigned char* ar = fv + axes_off + (size_t)a * (size_t)axis_sz;
        uint32_t atag = font_var_u32(ar);
        float amin = (float)font_var_i32(ar + 4) / 65536.0f;
        float adef = (float)font_var_i32(ar + 8) / 65536.0f;
        float amax = (float)font_var_i32(ar + 12) / 65536.0f;
        float user_val = adef;
        for (int r = 0; r < req_count; r++) {
            if (req_tags[r] == atag) {
                user_val = req_vals[r];
                break;
            }
        }
        if (user_val < amin) user_val = amin;
        if (user_val > amax) user_val = amax;

        float norm = 0.0f;
        if (user_val < adef && adef > amin) {
            norm = -(adef - user_val) / (adef - amin);
        } else if (user_val > adef && amax > adef) {
            norm = (user_val - adef) / (amax - adef);
        }
        if (norm < -1.0f) norm = -1.0f;
        if (norm > 1.0f)  norm = 1.0f;
        font->norm_coords[a] = norm;
    }

    /* Apply optional avar 1.0 piecewise-linear axis segment mapping. */
    uint32_t avar_off = 0, avar_len = 0;
    if (font_var_find_table(font, font_var_tag4('a', 'v', 'a', 'r'), &avar_off, &avar_len) &&
        avar_len >= 8) {
        const unsigned char* av = font->file_data + avar_off;
        if (font_var_u16(av) == 1 && font_var_u16(av + 6) == axis_cnt) {
            size_t pos = 8;
            for (uint16_t a = 0; a < axis_cnt; a++) {
                if (pos + 2 > avar_len) break;
                uint16_t map_cnt = font_var_u16(av + pos);
                pos += 2;
                if (pos + (size_t)map_cnt * 4 > avar_len) break;
                if (map_cnt >= 2) {
                    float v = font->norm_coords[a];
                    float prev_from = (float)font_var_i16(av + pos) / 16384.0f;
                    float prev_to   = (float)font_var_i16(av + pos + 2) / 16384.0f;
                    if (v <= prev_from) {
                        font->norm_coords[a] = prev_to;
                    } else {
                        int mapped = 0;
                        for (uint16_t m = 1; m < map_cnt; m++) {
                            float cur_from = (float)font_var_i16(av + pos + (size_t)m * 4) / 16384.0f;
                            float cur_to   = (float)font_var_i16(av + pos + (size_t)m * 4 + 2) / 16384.0f;
                            if (v <= cur_from) {
                                if (cur_from > prev_from) {
                                    float t = (v - prev_from) / (cur_from - prev_from);
                                    font->norm_coords[a] = prev_to + t * (cur_to - prev_to);
                                } else {
                                    font->norm_coords[a] = cur_to;
                                }
                                mapped = 1;
                                break;
                            }
                            prev_from = cur_from;
                            prev_to = cur_to;
                        }
                        if (!mapped) font->norm_coords[a] = prev_to;
                    }
                }
                pos += (size_t)map_cnt * 4;
            }
        }
    }

    /* Quantize normalized axis coordinates to F2Dot14 as specified by OpenType. */
    for (int a = 0; a < font->axis_count; a++) {
        float q = roundf(font->norm_coords[a] * 16384.0f) / 16384.0f;
        if (q < -1.0f) q = -1.0f;
        if (q > 1.0f)  q = 1.0f;
        font->norm_coords[a] = q;
        if (fabsf(q) > 0.0f) font->has_active_variation = 1;
    }
}

/* Unpack OpenType gvar packed point numbers.
 * Returns 1 on success, 0 on bounds failure.
 * When *out_all_points == 1, *out_count == 0 and caller applies deltas to all points.
 */
static int font_var_unpack_points(const unsigned char* base, size_t limit,
                                  size_t* io_pos, uint16_t* out_pts,
                                  int max_pts, int* out_count, int* out_all_points) {
    size_t pos = *io_pos;
    if (pos >= limit) return 0;
    uint8_t b0 = base[pos++];
    if (b0 == 0) {
        *io_pos = pos;
        *out_count = 0;
        *out_all_points = 1;
        return 1;
    }
    int count = 0;
    if (b0 & 0x80) {
        if (pos >= limit) return 0;
        count = (((int)(b0 & 0x7F)) << 8) | (int)base[pos++];
    } else {
        count = (int)b0;
    }
    if (count < 0 || count > max_pts) return 0;
    uint16_t cur = 0;
    int idx = 0;
    while (idx < count) {
        if (pos >= limit) return 0;
        uint8_t ctrl = base[pos++];
        int words = (ctrl & 0x80) != 0;
        int run = (int)(ctrl & 0x7F) + 1;
        if (idx + run > count) return 0;
        for (int r = 0; r < run; r++) {
            uint16_t delta = 0;
            if (words) {
                if (pos + 2 > limit) return 0;
                delta = font_var_u16(base + pos);
                pos += 2;
            } else {
                if (pos + 1 > limit) return 0;
                delta = (uint16_t)base[pos++];
            }
            cur = (uint16_t)(cur + delta);
            out_pts[idx++] = cur;
        }
    }
    *io_pos = pos;
    *out_count = count;
    *out_all_points = 0;
    return 1;
}

/* Unpack OpenType gvar packed signed deltas (`count` values). */
static int font_var_unpack_deltas(const unsigned char* base, size_t limit,
                                  size_t* io_pos, int32_t* out_deltas, int count) {
    size_t pos = *io_pos;
    int idx = 0;
    while (idx < count) {
        if (pos >= limit) return 0;
        uint8_t ctrl = base[pos++];
        int are_zero  = (ctrl & 0x80) != 0;
        int are_words = (ctrl & 0x40) != 0;
        int run = (int)(ctrl & 0x3F) + 1;
        if (idx + run > count) return 0;
        if (are_zero) {
            for (int r = 0; r < run; r++) out_deltas[idx++] = 0;
        } else if (are_words) {
            if (pos + (size_t)run * 2 > limit) return 0;
            for (int r = 0; r < run; r++) {
                out_deltas[idx++] = (int32_t)font_var_i16(base + pos);
                pos += 2;
            }
        } else {
            if (pos + (size_t)run > limit) return 0;
            for (int r = 0; r < run; r++) {
                out_deltas[idx++] = (int32_t)(int8_t)base[pos++];
            }
        }
    }
    *io_pos = pos;
    return 1;
}

/* OpenType IUP (Interpolate Untouched Points) along one contour for one axis. */
static void font_var_iup_contour_axis(const int32_t* orig, float* delta,
                                      const uint8_t* touched,
                                      int first, int last) {
    if (first > last) return;
    int first_touched = -1;
    int prev_touched = -1;
    for (int i = first; i <= last; i++) {
        if (touched[i]) {
            if (first_touched < 0) first_touched = i;
            prev_touched = i;
        }
    }
    if (first_touched < 0) return; /* No touched points in contour. */
    if (first_touched == prev_touched) {
        /* Single touched point: uniform shift across entire contour. */
        float d = delta[first_touched];
        for (int i = first; i <= last; i++) delta[i] = d;
        return;
    }

    int cur_t = first_touched;
    for (;;) {
        int next_t = -1;
        for (int i = cur_t + 1; i <= last; i++) {
            if (touched[i]) { next_t = i; break; }
        }
        int wrapped = 0;
        if (next_t < 0) {
            next_t = first_touched;
            wrapped = 1;
        }

        int32_t cA = orig[cur_t];
        int32_t cB = orig[next_t];
        float dA = delta[cur_t];
        float dB = delta[next_t];
        int32_t c_min = (cA <= cB) ? cA : cB;
        int32_t c_max = (cA <= cB) ? cB : cA;
        float d_min = (cA <= cB) ? dA : dB;
        float d_max = (cA <= cB) ? dB : dA;

        int p = (cur_t == last) ? first : (cur_t + 1);
        while (p != next_t) {
            if (!touched[p]) {
                int32_t c = orig[p];
                if (c <= c_min) {
                    delta[p] = d_min;
                } else if (c >= c_max) {
                    delta[p] = d_max;
                } else {
                    float t = (float)(c - cA) / (float)(cB - cA);
                    delta[p] = dA + t * (dB - dA);
                }
            }
            p = (p == last) ? first : (p + 1);
        }

        if (wrapped) break;
        cur_t = next_t;
    }
}

/* Accumulate all active gvar TupleVariation deltas into dx_acc / dy_acc
 * for `total_pts = n_geom_pts + 4` (geometry points + 4 phantom points).
 */
static void font_var_apply_gvar_deltas(const FontData* font, int glyph_index,
                                       const int32_t* orig_x, const int32_t* orig_y,
                                       const uint16_t* end_pts, int num_contours,
                                       int n_geom_pts, float* dx_acc, float* dy_acc) {
    int total_pts = n_geom_pts + 4;
    for (int i = 0; i < total_pts; i++) {
        dx_acc[i] = 0.0f;
        dy_acc[i] = 0.0f;
    }
    if (!font->has_active_variation || font->gvar_len < 20 || glyph_index < 0) return;

    const unsigned char* gv = font->file_data + font->gvar_off;
    size_t gv_len = (size_t)font->gvar_len;
    int axis_cnt = (int)font_var_u16(gv + 4);
    uint16_t shared_cnt = font_var_u16(gv + 6);
    uint32_t shared_off = font_var_u32(gv + 8);
    uint16_t glyph_cnt  = font_var_u16(gv + 12);
    uint16_t gv_flags   = font_var_u16(gv + 14);
    uint32_t data_array_off = font_var_u32(gv + 16);

    if (axis_cnt != font->axis_count || glyph_index >= (int)glyph_cnt) return;

    uint32_t g_off0 = 0, g_off1 = 0;
    if (gv_flags & 1) {
        size_t idx_pos = 20 + (size_t)glyph_index * 4;
        if (idx_pos + 8 > gv_len) return;
        g_off0 = font_var_u32(gv + idx_pos);
        g_off1 = font_var_u32(gv + idx_pos + 4);
    } else {
        size_t idx_pos = 20 + (size_t)glyph_index * 2;
        if (idx_pos + 4 > gv_len) return;
        g_off0 = (uint32_t)font_var_u16(gv + idx_pos) * 2u;
        g_off1 = (uint32_t)font_var_u16(gv + idx_pos + 2) * 2u;
    }
    if (g_off1 <= g_off0) return;
    if ((size_t)data_array_off > gv_len || (size_t)g_off1 > gv_len - (size_t)data_array_off) return;

    const unsigned char* rec = gv + data_array_off + g_off0;
    size_t rec_len = (size_t)(g_off1 - g_off0);
    if (rec_len < 4) return;

    uint16_t tvc_raw = font_var_u16(rec);
    uint16_t ser_off = font_var_u16(rec + 2);
    int tuple_cnt = (int)(tvc_raw & 0x0FFFu);
    int share_pts = (tvc_raw & 0x8000u) != 0;
    if (tuple_cnt <= 0 || (size_t)ser_off >= rec_len) return;

    uint16_t* shared_pts = (uint16_t*)malloc((size_t)total_pts * sizeof(uint16_t));
    uint16_t* priv_pts   = (uint16_t*)malloc((size_t)total_pts * sizeof(uint16_t));
    int32_t*  raw_dx     = (int32_t*)malloc((size_t)total_pts * sizeof(int32_t));
    int32_t*  raw_dy     = (int32_t*)malloc((size_t)total_pts * sizeof(int32_t));
    float*    tup_dx     = (float*)malloc((size_t)total_pts * sizeof(float));
    float*    tup_dy     = (float*)malloc((size_t)total_pts * sizeof(float));
    uint8_t*  touched    = (uint8_t*)malloc((size_t)total_pts * sizeof(uint8_t));
    if (!shared_pts || !priv_pts || !raw_dx || !raw_dy || !tup_dx || !tup_dy || !touched) {
        free(shared_pts); free(priv_pts); free(raw_dx); free(raw_dy);
        free(tup_dx); free(tup_dy); free(touched);
        return;
    }

    size_t data_pos = (size_t)ser_off;
    int shared_pt_cnt = 0;
    int shared_all_pts = 1;
    if (share_pts) {
        if (!font_var_unpack_points(rec, rec_len, &data_pos, shared_pts,
                                    total_pts, &shared_pt_cnt, &shared_all_pts)) {
            free(shared_pts); free(priv_pts); free(raw_dx); free(raw_dy);
            free(tup_dx); free(tup_dy); free(touched);
            return;
        }
    }

    size_t hdr_pos = 4;
    for (int t = 0; t < tuple_cnt; t++) {
        if (hdr_pos + 4 > (size_t)ser_off || hdr_pos + 4 > rec_len) break;
        uint16_t var_data_sz = font_var_u16(rec + hdr_pos);
        uint16_t tup_idx     = font_var_u16(rec + hdr_pos + 2);
        hdr_pos += 4;

        int has_emb   = (tup_idx & 0x8000u) != 0;
        int has_inter = (tup_idx & 0x4000u) != 0;
        int has_priv  = (tup_idx & 0x2000u) != 0;
        uint16_t sh_idx = (uint16_t)(tup_idx & 0x0FFFu);

        float peak[FONT_VAR_MAX_AXES];
        float inter_start[FONT_VAR_MAX_AXES];
        float inter_end[FONT_VAR_MAX_AXES];

        if (has_emb) {
            if (hdr_pos + (size_t)axis_cnt * 2 > rec_len) break;
            for (int a = 0; a < axis_cnt; a++) {
                peak[a] = (float)font_var_i16(rec + hdr_pos + (size_t)a * 2) / 16384.0f;
            }
            hdr_pos += (size_t)axis_cnt * 2;
        } else {
            if (sh_idx >= shared_cnt) break;
            size_t sh_stride = (size_t)axis_cnt * 2u;
            if ((size_t)shared_off > gv_len || ((size_t)sh_idx + 1u) > (gv_len - (size_t)shared_off) / sh_stride) break;
            size_t sh_byte = (size_t)shared_off + (size_t)sh_idx * sh_stride;
            for (int a = 0; a < axis_cnt; a++) {
                peak[a] = (float)font_var_i16(gv + sh_byte + (size_t)a * 2) / 16384.0f;
            }
        }

        if (has_inter) {
            if (hdr_pos + (size_t)axis_cnt * 4 > rec_len) break;
            for (int a = 0; a < axis_cnt; a++) {
                inter_start[a] = (float)font_var_i16(rec + hdr_pos + (size_t)a * 2) / 16384.0f;
            }
            hdr_pos += (size_t)axis_cnt * 2;
            for (int a = 0; a < axis_cnt; a++) {
                inter_end[a] = (float)font_var_i16(rec + hdr_pos + (size_t)a * 2) / 16384.0f;
            }
            hdr_pos += (size_t)axis_cnt * 2;
        }

        size_t next_data_pos = data_pos + (size_t)var_data_sz;
        if (next_data_pos > rec_len) break;

        /* Compute OpenType TupleVariation scalar S in [0, 1]. */
        float scalar = 1.0f;
        for (int a = 0; a < axis_cnt; a++) {
            float pk = peak[a];
            float coord = font->norm_coords[a];
            if (pk == 0.0f) continue;
            if (coord == 0.0f) { scalar = 0.0f; break; }
            if (has_inter) {
                float st = inter_start[a];
                float en = inter_end[a];
                if (st > pk || pk > en || (st < 0.0f && en > 0.0f && pk != 0.0f)) continue;
                if (coord < st || coord > en) { scalar = 0.0f; break; }
                if (coord < pk) {
                    if (pk > st) scalar *= (coord - st) / (pk - st);
                } else if (coord > pk) {
                    if (en > pk) scalar *= (en - coord) / (en - pk);
                }
            } else {
                if ((coord < 0.0f && pk > 0.0f) || (coord > 0.0f && pk < 0.0f)) {
                    scalar = 0.0f;
                    break;
                }
                if (fabsf(coord) > fabsf(pk)) {
                    scalar = 0.0f;
                    break;
                }
                scalar *= coord / pk;
            }
        }

        if (scalar != 0.0f) {
            size_t cur_pos = data_pos;
            const uint16_t* active_pts = shared_pts;
            int active_pt_cnt = shared_pt_cnt;
            int active_all = shared_all_pts;

            if (has_priv) {
                if (!font_var_unpack_points(rec, next_data_pos, &cur_pos, priv_pts,
                                            total_pts, &active_pt_cnt, &active_all)) {
                    data_pos = next_data_pos;
                    continue;
                }
                active_pts = priv_pts;
            }

            int n_deltas = active_all ? total_pts : active_pt_cnt;
            if (n_deltas > 0 && n_deltas <= total_pts &&
                font_var_unpack_deltas(rec, next_data_pos, &cur_pos, raw_dx, n_deltas) &&
                font_var_unpack_deltas(rec, next_data_pos, &cur_pos, raw_dy, n_deltas)) {
                if (active_all) {
                    for (int p = 0; p < total_pts; p++) {
                        dx_acc[p] += scalar * (float)raw_dx[p];
                        dy_acc[p] += scalar * (float)raw_dy[p];
                    }
                } else {
                    memset(touched, 0, (size_t)total_pts);
                    for (int p = 0; p < total_pts; p++) {
                        tup_dx[p] = 0.0f;
                        tup_dy[p] = 0.0f;
                    }
                    for (int k = 0; k < active_pt_cnt; k++) {
                        uint16_t pt = active_pts[k];
                        if ((int)pt < total_pts) {
                            touched[pt] = 1;
                            tup_dx[pt] = (float)raw_dx[k];
                            tup_dy[pt] = (float)raw_dy[k];
                        }
                    }
                    if (num_contours > 0) {
                        int c_first = 0;
                        for (int c = 0; c < num_contours; c++) {
                            int c_last = (int)end_pts[c];
                            if (c_last >= n_geom_pts) c_last = n_geom_pts - 1;
                            if (c_last >= c_first) {
                                font_var_iup_contour_axis(orig_x, tup_dx, touched, c_first, c_last);
                                font_var_iup_contour_axis(orig_y, tup_dy, touched, c_first, c_last);
                                c_first = c_last + 1;
                            }
                        }
                    }
                    for (int p = 0; p < total_pts; p++) {
                        dx_acc[p] += scalar * tup_dx[p];
                        dy_acc[p] += scalar * tup_dy[p];
                    }
                }
            }
        }

        data_pos = next_data_pos;
    }

    free(shared_pts);
    free(priv_pts);
    free(raw_dx);
    free(raw_dy);
    free(tup_dx);
    free(tup_dy);
    free(touched);
}

/* Build varied stbtt_vertex array and compute varied horizontal advance (in font units). */
static int font_var_get_glyph_shape_and_advance(const FontData* font, int glyph_index,
                                                int depth, stbtt_vertex** pvertices,
                                                int* out_advance_fu) {
    if (pvertices) *pvertices = NULL;
    int orig_adv = 0, orig_lsb = 0;
    stbtt_GetGlyphHMetrics(&font->info, glyph_index, &orig_adv, &orig_lsb);
    if (out_advance_fu) *out_advance_fu = orig_adv;
    if (depth > 8 || glyph_index < 0) return 0;

    int g = font_var_get_glyf_offset(font, glyph_index);
    if (g < 0) {
        /* Empty outline (e.g. space): still apply phantom-point advance variation. */
        int32_t ox[4] = { -orig_lsb, -orig_lsb + orig_adv, 0, 0 };
        int32_t oy[4] = { 0, 0, 0, 0 };
        float dx[4], dy[4];
        font_var_apply_gvar_deltas(font, glyph_index, ox, oy, NULL, 0, 0, dx, dy);
        int32_t p0 = (int32_t)lrintf((float)ox[0] + dx[0]);
        int32_t p1 = (int32_t)lrintf((float)ox[1] + dx[1]);
        if (out_advance_fu && p1 >= p0) *out_advance_fu = (int)(p1 - p0);
        return 0;
    }
    if ((size_t)g + 10 > font->file_size) return 0;

    const unsigned char* data = font->file_data;
    int16_t num_contours = font_var_i16(data + g);
    int16_t xmin = font_var_i16(data + g + 2);

    if (num_contours == 0) return 0;

    if (num_contours > 0) {
        size_t end_pts_off = (size_t)g + 10;
        if (end_pts_off + (size_t)num_contours * 2 + 2 > font->file_size) return 0;
        uint16_t ins_len = font_var_u16(data + end_pts_off + (size_t)num_contours * 2);
        size_t pts_off = end_pts_off + (size_t)num_contours * 2 + 2 + (size_t)ins_len;
        if (pts_off > font->file_size) return 0;

        int n = 1 + (int)font_var_u16(data + end_pts_off + (size_t)num_contours * 2 - 2);
        if (n <= 0 || n + 4 > FONT_VAR_MAX_POINTS) return 0;

        uint16_t* end_pts = (uint16_t*)malloc((size_t)num_contours * sizeof(uint16_t));
        uint8_t*  pflags  = (uint8_t*)malloc((size_t)n * sizeof(uint8_t));
        int32_t*  ox      = (int32_t*)malloc((size_t)(n + 4) * sizeof(int32_t));
        int32_t*  oy      = (int32_t*)malloc((size_t)(n + 4) * sizeof(int32_t));
        float*    dx      = (float*)malloc((size_t)(n + 4) * sizeof(float));
        float*    dy      = (float*)malloc((size_t)(n + 4) * sizeof(float));
        if (!end_pts || !pflags || !ox || !oy || !dx || !dy) {
            free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
            return 0;
        }

        for (int c = 0; c < (int)num_contours; c++) {
            end_pts[c] = font_var_u16(data + end_pts_off + (size_t)c * 2);
            if ((c > 0 && end_pts[c] <= end_pts[c - 1]) || (int)end_pts[c] >= n) {
                free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
                return 0;
            }
        }

        size_t p = pts_off;
        uint8_t fl = 0, fl_rep = 0;
        for (int i = 0; i < n; i++) {
            if (fl_rep == 0) {
                if (p >= font->file_size) {
                    free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
                    return 0;
                }
                fl = data[p++];
                if (fl & 8) {
                    if (p >= font->file_size) {
                        free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
                        return 0;
                    }
                    fl_rep = data[p++];
                }
            } else {
                fl_rep--;
            }
            pflags[i] = fl;
        }

        int32_t cur_x = 0;
        for (int i = 0; i < n; i++) {
            uint8_t f = pflags[i];
            if (f & 2) {
                if (p >= font->file_size) {
                    free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
                    return 0;
                }
                int32_t d = (int32_t)data[p++];
                cur_x += (f & 16) ? d : -d;
            } else if (!(f & 16)) {
                if (p + 2 > font->file_size) {
                    free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
                    return 0;
                }
                cur_x += (int32_t)font_var_i16(data + p);
                p += 2;
            }
            ox[i] = cur_x;
        }

        int32_t cur_y = 0;
        for (int i = 0; i < n; i++) {
            uint8_t f = pflags[i];
            if (f & 4) {
                if (p >= font->file_size) {
                    free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
                    return 0;
                }
                int32_t d = (int32_t)data[p++];
                cur_y += (f & 32) ? d : -d;
            } else if (!(f & 32)) {
                if (p + 2 > font->file_size) {
                    free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
                    return 0;
                }
                cur_y += (int32_t)font_var_i16(data + p);
                p += 2;
            }
            oy[i] = cur_y;
        }

        /* 4 TrueType phantom points. */
        ox[n + 0] = (int32_t)xmin - (int32_t)orig_lsb;
        oy[n + 0] = 0;
        ox[n + 1] = ((int32_t)xmin - (int32_t)orig_lsb) + (int32_t)orig_adv;
        oy[n + 1] = 0;
        ox[n + 2] = 0;
        oy[n + 2] = 0;
        ox[n + 3] = 0;
        oy[n + 3] = 0;

        font_var_apply_gvar_deltas(font, glyph_index, ox, oy, end_pts,
                                   (int)num_contours, n, dx, dy);

        int32_t p0_x = (int32_t)lrintf((float)ox[n + 0] + dx[n + 0]);
        int32_t p1_x = (int32_t)lrintf((float)ox[n + 1] + dx[n + 1]);
        int32_t lsb_shift = p0_x - ox[n + 0];
        if (out_advance_fu && p1_x >= p0_x) *out_advance_fu = (int)(p1_x - p0_x);

        if (!pvertices) {
            free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
            return 0;
        }

        for (int i = 0; i < n; i++) {
            ox[i] = (int32_t)lrintf((float)ox[i] + dx[i]) - lsb_shift;
            oy[i] = (int32_t)lrintf((float)oy[i] + dy[i]);
        }

        int max_verts = n + 3 * (int)num_contours;
        stbtt_vertex* vertices = (stbtt_vertex*)STBTT_malloc((size_t)max_verts * sizeof(stbtt_vertex),
                                                             font->info.userdata);
        if (!vertices) {
            free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
            return 0;
        }

        int num_vertices = 0;
        int c_start = 0;
        for (int c = 0; c < (int)num_contours; c++) {
            int c_end = (int)end_pts[c];
            if (c_end >= n) c_end = n - 1;
            if (c_end < c_start) continue;

            int start_off = !(pflags[c_start] & 1);
            int32_t sx = 0, sy = 0, cx = 0, cy = 0, scx = 0, scy = 0;
            int was_off = 0;
            int idx = c_start;

            if (start_off) {
                scx = ox[c_start];
                scy = oy[c_start];
                int next_i = (c_start < c_end) ? (c_start + 1) : c_start;
                if (!(pflags[next_i] & 1)) {
                    sx = (ox[c_start] + ox[next_i]) >> 1;
                    sy = (oy[c_start] + oy[next_i]) >> 1;
                } else {
                    sx = ox[next_i];
                    sy = oy[next_i];
                    idx = next_i;
                }
            } else {
                sx = ox[c_start];
                sy = oy[c_start];
            }
            stbtt_setvertex(&vertices[num_vertices++], STBTT_vmove,
                            (stbtt_vertex_type)sx, (stbtt_vertex_type)sy, 0, 0);

            for (int i = idx + 1; i <= c_end; i++) {
                int32_t x = ox[i];
                int32_t y = oy[i];
                if (!(pflags[i] & 1)) {
                    if (was_off) {
                        stbtt_setvertex(&vertices[num_vertices++], STBTT_vcurve,
                                        (stbtt_vertex_type)((cx + x) >> 1),
                                        (stbtt_vertex_type)((cy + y) >> 1),
                                        (stbtt_vertex_type)cx, (stbtt_vertex_type)cy);
                    }
                    cx = x;
                    cy = y;
                    was_off = 1;
                } else {
                    if (was_off) {
                        stbtt_setvertex(&vertices[num_vertices++], STBTT_vcurve,
                                        (stbtt_vertex_type)x, (stbtt_vertex_type)y,
                                        (stbtt_vertex_type)cx, (stbtt_vertex_type)cy);
                    } else {
                        stbtt_setvertex(&vertices[num_vertices++], STBTT_vline,
                                        (stbtt_vertex_type)x, (stbtt_vertex_type)y, 0, 0);
                    }
                    was_off = 0;
                }
            }
            num_vertices = stbtt__close_shape(vertices, num_vertices, was_off, start_off,
                                              sx, sy, scx, scy, cx, cy);
            c_start = c_end + 1;
        }

        free(end_pts); free(pflags); free(ox); free(oy); free(dx); free(dy);
        *pvertices = vertices;
        return num_vertices;
    }

    /* Composite glyph (num_contours < 0). */
    uint16_t comp_flags_arr[FONT_VAR_MAX_COMPS];
    uint16_t comp_gidx_arr[FONT_VAR_MAX_COMPS];
    float    comp_mtx[FONT_VAR_MAX_COMPS][6];
    int32_t  ox[FONT_VAR_MAX_COMPS + 4];
    int32_t  oy[FONT_VAR_MAX_COMPS + 4];
    float    dx[FONT_VAR_MAX_COMPS + 4];
    float    dy[FONT_VAR_MAX_COMPS + 4];

    size_t pos = (size_t)g + 10;
    int n_comp = 0;
    int more = 1;
    while (more && n_comp < FONT_VAR_MAX_COMPS) {
        if (pos + 4 > font->file_size) return 0;
        uint16_t cflags = font_var_u16(data + pos);
        uint16_t cgidx  = font_var_u16(data + pos + 2);
        pos += 4;
        float mtx[6] = { 1.0f, 0.0f, 0.0f, 1.0f, 0.0f, 0.0f };
        if (cflags & 2) {
            if (cflags & 1) {
                if (pos + 4 > font->file_size) return 0;
                mtx[4] = (float)font_var_i16(data + pos);
                mtx[5] = (float)font_var_i16(data + pos + 2);
                pos += 4;
            } else {
                if (pos + 2 > font->file_size) return 0;
                mtx[4] = (float)(int8_t)data[pos];
                mtx[5] = (float)(int8_t)data[pos + 1];
                pos += 2;
            }
        } else {
            size_t skip = (cflags & 1) ? 4u : 2u;
            if (skip > font->file_size - pos) return 0;
            pos += skip;
        }
        if (cflags & (1 << 3)) {
            if (pos + 2 > font->file_size) return 0;
            mtx[0] = mtx[3] = (float)font_var_i16(data + pos) / 16384.0f;
            pos += 2;
        } else if (cflags & (1 << 6)) {
            if (pos + 4 > font->file_size) return 0;
            mtx[0] = (float)font_var_i16(data + pos) / 16384.0f;
            mtx[3] = (float)font_var_i16(data + pos + 2) / 16384.0f;
            pos += 4;
        } else if (cflags & (1 << 7)) {
            if (pos + 8 > font->file_size) return 0;
            mtx[0] = (float)font_var_i16(data + pos) / 16384.0f;
            mtx[1] = (float)font_var_i16(data + pos + 2) / 16384.0f;
            mtx[2] = (float)font_var_i16(data + pos + 4) / 16384.0f;
            mtx[3] = (float)font_var_i16(data + pos + 6) / 16384.0f;
            pos += 8;
        }
        comp_flags_arr[n_comp] = cflags;
        comp_gidx_arr[n_comp]  = cgidx;
        memcpy(comp_mtx[n_comp], mtx, sizeof(mtx));
        ox[n_comp] = (int32_t)lrintf(mtx[4]);
        oy[n_comp] = (int32_t)lrintf(mtx[5]);
        n_comp++;
        more = (cflags & (1 << 5)) != 0;
    }

    ox[n_comp + 0] = (int32_t)xmin - (int32_t)orig_lsb;
    oy[n_comp + 0] = 0;
    ox[n_comp + 1] = ((int32_t)xmin - (int32_t)orig_lsb) + (int32_t)orig_adv;
    oy[n_comp + 1] = 0;
    ox[n_comp + 2] = 0;
    oy[n_comp + 2] = 0;
    ox[n_comp + 3] = 0;
    oy[n_comp + 3] = 0;

    font_var_apply_gvar_deltas(font, glyph_index, ox, oy, NULL, 0, n_comp, dx, dy);

    int32_t p0_x = (int32_t)lrintf((float)ox[n_comp + 0] + dx[n_comp + 0]);
    int32_t p1_x = (int32_t)lrintf((float)ox[n_comp + 1] + dx[n_comp + 1]);
    int32_t lsb_shift = p0_x - ox[n_comp + 0];
    if (out_advance_fu && p1_x >= p0_x) *out_advance_fu = (int)(p1_x - p0_x);

    stbtt_vertex* vertices = NULL;
    int num_vertices = 0;
    for (int c = 0; c < n_comp; c++) {
        stbtt_vertex* comp_verts = NULL;
        int comp_adv = 0;
        int comp_num = font_var_get_glyph_shape_and_advance(
            font, (int)comp_gidx_arr[c], depth + 1,
            pvertices ? &comp_verts : NULL, &comp_adv);
        if ((comp_flags_arr[c] & 0x0200u) && out_advance_fu) {
            *out_advance_fu = comp_adv;
        }
        if (pvertices && comp_num > 0 && comp_verts) {
            float* mtx = comp_mtx[c];
            float tx = mtx[4] + dx[c] - (float)lsb_shift;
            float ty = mtx[5] + dy[c];
            float ms = (float)STBTT_sqrt(mtx[0] * mtx[0] + mtx[1] * mtx[1]);
            float ns = (float)STBTT_sqrt(mtx[2] * mtx[2] + mtx[3] * mtx[3]);
            for (int i = 0; i < comp_num; i++) {
                stbtt_vertex* v = &comp_verts[i];
                float x = (float)v->x, y = (float)v->y;
                v->x = (stbtt_vertex_type)lrintf(ms * (mtx[0] * x + mtx[2] * y + tx));
                v->y = (stbtt_vertex_type)lrintf(ns * (mtx[1] * x + mtx[3] * y + ty));
                x = (float)v->cx; y = (float)v->cy;
                v->cx = (stbtt_vertex_type)lrintf(ms * (mtx[0] * x + mtx[2] * y + tx));
                v->cy = (stbtt_vertex_type)lrintf(ns * (mtx[1] * x + mtx[3] * y + ty));
            }
            if (comp_num > FONT_VAR_MAX_VERTS || num_vertices > FONT_VAR_MAX_VERTS - comp_num) {
                STBTT_free(vertices, font->info.userdata);
                STBTT_free(comp_verts, font->info.userdata);
                return 0;
            }
            stbtt_vertex* tmp = (stbtt_vertex*)STBTT_malloc(
                (size_t)(num_vertices + comp_num) * sizeof(stbtt_vertex), font->info.userdata);
            if (!tmp) {
                STBTT_free(vertices, font->info.userdata);
                STBTT_free(comp_verts, font->info.userdata);
                return 0;
            }
            if (num_vertices > 0) memcpy(tmp, vertices, (size_t)num_vertices * sizeof(stbtt_vertex));
            memcpy(tmp + num_vertices, comp_verts, (size_t)comp_num * sizeof(stbtt_vertex));
            STBTT_free(vertices, font->info.userdata);
            STBTT_free(comp_verts, font->info.userdata);
            vertices = tmp;
            num_vertices += comp_num;
        } else if (comp_verts) {
            STBTT_free(comp_verts, font->info.userdata);
        }
    }

    if (pvertices) *pvertices = vertices;
    return num_vertices;
}

static int64_t font_var_rasterize_glyph(FontData* font, int glyph_index, float scale) {
    if (!font || !isfinite(scale) || scale <= 0.0f) return 0;
    stbtt_vertex* vertices = NULL;
    int adv_unused = 0;
    int num_verts = font_var_get_glyph_shape_and_advance(font, glyph_index, 0, &vertices, &adv_unused);
    if (num_verts <= 0 || !vertices) {
        if (vertices) STBTT_free(vertices, font->info.userdata);
        return 0;
    }

    int32_t vx_min = INT32_MAX, vy_min = INT32_MAX;
    int32_t vx_max = INT32_MIN, vy_max = INT32_MIN;
    for (int i = 0; i < num_verts; i++) {
        int32_t x = (int32_t)vertices[i].x;
        int32_t y = (int32_t)vertices[i].y;
        if (x < vx_min) vx_min = x;
        if (x > vx_max) vx_max = x;
        if (y < vy_min) vy_min = y;
        if (y > vy_max) vy_max = y;
        if (vertices[i].type == STBTT_vcurve) {
            int32_t cx = (int32_t)vertices[i].cx;
            int32_t cy = (int32_t)vertices[i].cy;
            if (cx < vx_min) vx_min = cx;
            if (cx > vx_max) vx_max = cx;
            if (cy < vy_min) vy_min = cy;
            if (cy > vy_max) vy_max = cy;
        }
    }
    if (vx_min >= vx_max || vy_min >= vy_max) {
        STBTT_free(vertices, font->info.userdata);
        return 0;
    }

    float fx0 = floorf((float)vx_min * scale);
    float fy0 = floorf((float)(-vy_max) * scale);
    float fx1 = ceilf((float)vx_max * scale);
    float fy1 = ceilf((float)(-vy_min) * scale);
    if (!isfinite(fx0) || !isfinite(fy0) || !isfinite(fx1) || !isfinite(fy1) ||
        fx0 < FONT_VAR_MIN_F32_I32 || fy0 < FONT_VAR_MIN_F32_I32 ||
        fx1 > FONT_VAR_MAX_F32_I32 || fy1 > FONT_VAR_MAX_F32_I32 ||
        (fx1 - fx0) <= 0.0f || (fy1 - fy0) <= 0.0f ||
        (fx1 - fx0) > 8192.0f || (fy1 - fy0) > 8192.0f) {
        STBTT_free(vertices, font->info.userdata);
        return 0;
    }
    int ix0 = (int)fx0;
    int iy0 = (int)fy0;
    int ix1 = (int)fx1;
    int iy1 = (int)fy1;
    int w = ix1 - ix0;
    int h = iy1 - iy0;
    if (w <= 0 || h <= 0 || w > 8192 || h > 8192) {
        STBTT_free(vertices, font->info.userdata);
        return 0;
    }

    unsigned char* pixels = (unsigned char*)STBTT_malloc((size_t)w * (size_t)h, font->info.userdata);
    if (!pixels) {
        STBTT_free(vertices, font->info.userdata);
        return 0;
    }
    stbtt__bitmap gbm;
    gbm.w = w;
    gbm.h = h;
    gbm.stride = w;
    gbm.pixels = pixels;
    stbtt_Rasterize(&gbm, 0.35f, vertices, num_verts, scale, scale, 0.0f, 0.0f,
                    ix0, iy0, 1, font->info.userdata);
    STBTT_free(vertices, font->info.userdata);

    BitmapData* bmp = (BitmapData*)malloc(sizeof(BitmapData));
    if (!bmp) {
        stbtt_FreeBitmap(pixels, NULL);
        return 0;
    }
    bmp->data = pixels;
    bmp->w    = w;
    bmp->h    = h;
    bmp->xoff = ix0;
    bmp->yoff = iy0;
    return (int64_t)(uintptr_t)bmp;
}

/* ================================================================
 * Font load / free
 * ================================================================ */

/* Trusted exact-selected font bytes only. Callers must complete manifest hash
 * and structural prevalidation before crossing this ownership boundary. */
int64_t rt_font_load_bytes(int64_t data_ptr, int64_t size) {
    if (!data_ptr || size < 12 || size > RT_FONT_MAX_BYTES || size > INT_MAX ||
        (uint64_t)size > SIZE_MAX) return 0;
    const unsigned char* source = (const unsigned char*)(uintptr_t)data_ptr;
    unsigned char* file_data = (unsigned char*)malloc((size_t)size);
    if (!file_data) return 0;
    memcpy(file_data, source, (size_t)size);

    /* A TTC index-0 lookup reads the first offset through byte 15. */
    if (size < 16 && file_data[0] == 't' && file_data[1] == 't' &&
        file_data[2] == 'c' && file_data[3] == 'f') {
        free(file_data);
        return 0;
    }
    int offset = stbtt_GetFontOffsetForIndex(file_data, 0);
    if (offset < 0 || (int64_t)offset > size - 12) {
        free(file_data);
        return 0;
    }
    FontData* font = (FontData*)calloc(1, sizeof(FontData));
    if (!font) { free(file_data); return 0; }
    font->file_data = file_data;
    font->file_size = (size_t)size;
    font->font_offset = offset;

    if (!stbtt_InitFont(&font->info, file_data, offset)) {
        free(file_data);
        free(font);
        return 0;
    }

    return (int64_t)(uintptr_t)font;
}

int64_t rt_font_load(const char* path) {
    if (!path) return 0;
    int ttc_index = 0;
    uint32_t req_tags[FONT_VAR_MAX_AXES];
    float req_vals[FONT_VAR_MAX_AXES];
    int req_count = 0;
    char* clean_path = NULL;

    FILE* f = rt_crt_fopen(path, "rb");
    if (!f) {
        /* Check for optional TTC index / OpenType axis fragment after last path separator. */
        const char* last_sep = strrchr(path, '/');
        const char* last_bsep = strrchr(path, '\\');
        if (last_bsep && (!last_sep || last_bsep > last_sep)) last_sep = last_bsep;
        const char* base_start = last_sep ? (last_sep + 1) : path;
        const char* frag = NULL;
        for (const char* s = base_start; *s; s++) {
            if (*s == '#' || *s == ';' || *s == '@') {
                frag = s;
                break;
            }
        }
        if (!frag || frag == path) return 0;
        size_t clean_len = (size_t)(frag - path);
        clean_path = (char*)malloc(clean_len + 1);
        if (!clean_path) return 0;
        memcpy(clean_path, path, clean_len);
        clean_path[clean_len] = '\0';
        font_var_parse_fragment(frag, &ttc_index, req_tags, req_vals, &req_count);
        f = rt_crt_fopen(clean_path, "rb");
        free(clean_path);
        if (!f) return 0;
    }

    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 0; }
    long size = ftell(f);
    if (size < 12 || size > RT_FONT_MAX_BYTES || size > INT_MAX || fseek(f, 0, SEEK_SET) != 0) {
        fclose(f);
        return 0;
    }
    unsigned char* bytes = (unsigned char*)malloc((size_t)size);
    if (!bytes) { fclose(f); return 0; }
    size_t read = fread(bytes, 1, (size_t)size, f);
    fclose(f);
    if (read != (size_t)size) { free(bytes); return 0; }
    if (size < 16 && bytes[0] == 't' && bytes[1] == 't' &&
        bytes[2] == 'c' && bytes[3] == 'f') {
        free(bytes);
        return 0;
    }
    int offset = stbtt_GetFontOffsetForIndex(bytes, ttc_index);
    if (offset < 0 || (long)offset > size - 12) {
        free(bytes);
        return 0;
    }
    FontData* font = (FontData*)calloc(1, sizeof(FontData));
    if (!font) { free(bytes); return 0; }
    font->file_data = bytes;
    font->file_size = (size_t)size;
    font->font_offset = offset;
    if (!stbtt_InitFont(&font->info, bytes, offset)) {
        free(bytes);
        free(font);
        return 0;
    }
    if (req_count > 0) {
        font_var_setup_axes(font, req_tags, req_vals, req_count);
    }
    return (int64_t)(uintptr_t)font;
}

void rt_font_free(int64_t handle) {
    if (!handle) return;
    FontData* font = (FontData*)(uintptr_t)handle;
    if (font->file_data) free(font->file_data);
    free(font);
}

/* ================================================================
 * Glyph bitmap
 * ================================================================ */

int64_t rt_font_glyph_bitmap(int64_t font_handle, int64_t codepoint, double size) {
    if (!font_handle || !isfinite(size) || size <= 0.0) return 0;
    FontData* font = (FontData*)(uintptr_t)font_handle;

    float scale = stbtt_ScaleForPixelHeight(&font->info, (float)size);
    if (!isfinite(scale) || scale <= 0.0f) return 0;
    if (font->has_active_variation) {
        int glyph_index = stbtt_FindGlyphIndex(&font->info, (int)codepoint);
        if (glyph_index <= 0 && codepoint != 0) return 0;
        return font_var_rasterize_glyph(font, glyph_index, scale);
    }

    int w, h, xoff, yoff;
    unsigned char* pixels = stbtt_GetCodepointBitmap(
        &font->info, 0, scale, (int)codepoint, &w, &h, &xoff, &yoff);
    if (!pixels) return 0;

    BitmapData* bmp = (BitmapData*)malloc(sizeof(BitmapData));
    if (!bmp) {
        stbtt_FreeBitmap(pixels, NULL);
        return 0;
    }

    bmp->data = pixels;
    bmp->w    = w;
    bmp->h    = h;
    bmp->xoff = xoff;
    bmp->yoff = yoff;

    return (int64_t)(uintptr_t)bmp;
}

int64_t rt_font_glyph_index(int64_t font_handle, int64_t codepoint) {
    if (!font_handle) return 0;
    FontData* font = (FontData*)(uintptr_t)font_handle;
    return (int64_t)stbtt_FindGlyphIndex(&font->info, (int)codepoint);
}

int64_t rt_font_glyph_bitmap_index(int64_t font_handle, int64_t glyph_index, double size) {
    if (!font_handle || !isfinite(size) || size <= 0.0 || glyph_index < 0) return 0;
    FontData* font = (FontData*)(uintptr_t)font_handle;

    float scale = stbtt_ScaleForPixelHeight(&font->info, (float)size);
    if (!isfinite(scale) || scale <= 0.0f) return 0;
    if (font->has_active_variation) {
        return font_var_rasterize_glyph(font, (int)glyph_index, scale);
    }

    int w, h, xoff, yoff;
    unsigned char* pixels = stbtt_GetGlyphBitmap(
        &font->info, 0, scale, (int)glyph_index, &w, &h, &xoff, &yoff);
    if (!pixels) return 0;

    BitmapData* bmp = (BitmapData*)malloc(sizeof(BitmapData));
    if (!bmp) {
        stbtt_FreeBitmap(pixels, NULL);
        return 0;
    }

    bmp->data = pixels;
    bmp->w    = w;
    bmp->h    = h;
    bmp->xoff = xoff;
    bmp->yoff = yoff;

    return (int64_t)(uintptr_t)bmp;
}

int64_t rt_font_bitmap_width(int64_t bitmap_handle) {
    if (!bitmap_handle) return 0;
    return (int64_t)((BitmapData*)(uintptr_t)bitmap_handle)->w;
}

int64_t rt_font_bitmap_height(int64_t bitmap_handle) {
    if (!bitmap_handle) return 0;
    return (int64_t)((BitmapData*)(uintptr_t)bitmap_handle)->h;
}

int64_t rt_font_bitmap_xoff(int64_t bitmap_handle) {
    if (!bitmap_handle) return 0;
    return ((BitmapData*)(uintptr_t)bitmap_handle)->xoff;
}

int64_t rt_font_bitmap_yoff(int64_t bitmap_handle) {
    if (!bitmap_handle) return 0;
    return ((BitmapData*)(uintptr_t)bitmap_handle)->yoff;
}

int64_t rt_font_bitmap_get_pixel(int64_t bitmap_handle, int64_t x, int64_t y) {
    if (!bitmap_handle) return 0;
    BitmapData* bmp = (BitmapData*)(uintptr_t)bitmap_handle;

    if (x < 0 || x >= bmp->w || y < 0 || y >= bmp->h) return 0;

    return (int64_t)bmp->data[y * bmp->w + x];
}

void rt_font_bitmap_free(int64_t bitmap_handle) {
    if (!bitmap_handle) return;
    BitmapData* bmp = (BitmapData*)(uintptr_t)bitmap_handle;
    if (bmp->data) stbtt_FreeBitmap(bmp->data, NULL);
    free(bmp);
}

/* ================================================================
 * Glyph metrics
 * ================================================================ */

int64_t rt_font_glyph_advance(int64_t font_handle, int64_t codepoint, double size) {
    if (!font_handle || !isfinite(size) || size <= 0.0) return 0;
    FontData* font = (FontData*)(uintptr_t)font_handle;

    float scale = stbtt_ScaleForPixelHeight(&font->info, (float)size);
    if (!isfinite(scale) || scale <= 0.0f) return 0;
    if (font->has_active_variation) {
        int glyph_index = stbtt_FindGlyphIndex(&font->info, (int)codepoint);
        int adv = 0;
        font_var_get_glyph_shape_and_advance(font, glyph_index, 0, NULL, &adv);
        float px = (float)adv * scale;
        if (!isfinite(px) || px < FONT_VAR_MIN_F32_I32 || px > FONT_VAR_MAX_F32_I32) return 0;
        return (int64_t)px;
    }

    int advance, lsb;
    stbtt_GetCodepointHMetrics(&font->info, (int)codepoint, &advance, &lsb);
    float px = (float)advance * scale;
    if (!isfinite(px) || px < FONT_VAR_MIN_F32_I32 || px > FONT_VAR_MAX_F32_I32) return 0;
    return (int64_t)px;
}

int64_t rt_font_glyph_advance_index(int64_t font_handle, int64_t glyph_index, double size) {
    if (!font_handle || !isfinite(size) || size <= 0.0 || glyph_index < 0) return 0;
    FontData* font = (FontData*)(uintptr_t)font_handle;

    float scale = stbtt_ScaleForPixelHeight(&font->info, (float)size);
    if (!isfinite(scale) || scale <= 0.0f) return 0;
    if (font->has_active_variation) {
        int adv = 0;
        font_var_get_glyph_shape_and_advance(font, (int)glyph_index, 0, NULL, &adv);
        float px = (float)adv * scale;
        if (!isfinite(px) || px < FONT_VAR_MIN_F32_I32 || px > FONT_VAR_MAX_F32_I32) return 0;
        return (int64_t)px;
    }

    int advance, lsb;
    stbtt_GetGlyphHMetrics(&font->info, (int)glyph_index, &advance, &lsb);
    float px = (float)advance * scale;
    if (!isfinite(px) || px < FONT_VAR_MIN_F32_I32 || px > FONT_VAR_MAX_F32_I32) return 0;
    return (int64_t)px;
}

int64_t rt_font_line_height(int64_t font_handle, double size) {
    if (!font_handle || !isfinite(size) || size <= 0.0) return 0;
    FontData* font = (FontData*)(uintptr_t)font_handle;

    float scale = stbtt_ScaleForPixelHeight(&font->info, (float)size);
    if (!isfinite(scale) || scale <= 0.0f) return 0;

    int ascent, descent, line_gap;
    stbtt_GetFontVMetrics(&font->info, &ascent, &descent, &line_gap);
    float px = (float)(ascent - descent + line_gap) * scale;
    if (!isfinite(px) || px < FONT_VAR_MIN_F32_I32 || px > FONT_VAR_MAX_F32_I32) return 0;
    return (int64_t)px;
}

int64_t rt_font_ascent(int64_t font_handle, double size) {
    if (!font_handle || size <= 0.0) return 0;
    FontData* font = (FontData*)(uintptr_t)font_handle;

    float scale = stbtt_ScaleForPixelHeight(&font->info, (float)size);

    int ascent, descent, line_gap;
    stbtt_GetFontVMetrics(&font->info, &ascent, &descent, &line_gap);
    return (int64_t)(ascent * scale);
}

int64_t rt_font_descent(int64_t font_handle, double size) {
    if (!font_handle || size <= 0.0) return 0;
    FontData* font = (FontData*)(uintptr_t)font_handle;

    float scale = stbtt_ScaleForPixelHeight(&font->info, (float)size);

    int ascent, descent, line_gap;
    stbtt_GetFontVMetrics(&font->info, &ascent, &descent, &line_gap);
    return (int64_t)(descent * scale);
}

int64_t rt_font_line_gap(int64_t font_handle, double size) {
    if (!font_handle || size <= 0.0) return 0;
    FontData* font = (FontData*)(uintptr_t)font_handle;

    float scale = stbtt_ScaleForPixelHeight(&font->info, (float)size);

    int ascent, descent, line_gap;
    stbtt_GetFontVMetrics(&font->info, &ascent, &descent, &line_gap);
    return (int64_t)(line_gap * scale);
}
