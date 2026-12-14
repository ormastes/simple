#ifndef ENGINE2D_SIMD_BLEND_REFERENCE_H
#define ENGINE2D_SIMD_BLEND_REFERENCE_H

#include <stdint.h>

static uint32_t ref_translucent_channel(uint32_t source, uint32_t destination,
                                        uint32_t source_alpha, uint32_t destination_alpha,
                                        uint32_t output_alpha) {
    uint32_t source_premultiplied = (source * source_alpha + 127u) / 255u;
    uint32_t dest_premultiplied = (destination * destination_alpha + 127u) / 255u;
    uint32_t composite = source_premultiplied
        + (dest_premultiplied * (255u - source_alpha) + 127u) / 255u;
    uint32_t straight = (composite * 255u + output_alpha / 2u) / output_alpha;
    return straight > 255u ? 255u : straight;
}

/* Chrome 159 source-over reference (independent of the kernel helpers):
 * opaque dst -> round(s*a/255) + dst term, where the dst term is
 * (d*(256-a)) >> 8 for a solid colour and round(d*(255-a)/255) for an image;
 * translucent dst -> rounded premultiplied src-over, stored straight. */
static uint32_t blend_ref_rule(uint32_t s, uint32_t d, int solid) {
    uint32_t sa = s >> 24;
    if (sa == 255) return s;
    if (sa == 0) return d;
    uint32_t da = d >> 24;
    if (da != 255) {
        if (da == 0) return s;
        uint32_t oa = sa + (da * (255 - sa) + 127) / 255;
        uint32_t r = ref_translucent_channel((s >> 16) & 255, (d >> 16) & 255, sa, da, oa);
        uint32_t g = ref_translucent_channel((s >> 8) & 255, (d >> 8) & 255, sa, da, oa);
        uint32_t b = ref_translucent_channel(s & 255, d & 255, sa, da, oa);
        return (oa << 24) | (r << 16) | (g << 8) | b;
    }
    uint32_t out = 0xFF000000u;
    for (int sh = 16; sh >= 0; sh -= 8) {
        uint32_t sc = (s >> sh) & 255, dc = (d >> sh) & 255;
        uint32_t dt = solid ? (dc * (256 - sa)) >> 8 : (dc * (255 - sa) + 127) / 255;
        out |= ((sc * sa + 127) / 255 + dt) << sh;
    }
    return out;
}

static uint32_t blend_ref(uint32_t s, uint32_t d) { return blend_ref_rule(s, d, 0); }
static inline uint32_t blend_ref_solid(uint32_t s, uint32_t d) { return blend_ref_rule(s, d, 1); }

#endif
