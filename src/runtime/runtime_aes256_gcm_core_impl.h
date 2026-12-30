/*
 * AES-256-GCM (FIPS 197, NIST SP 800-38D, 96-bit nonce), constant time.
 *
 * Self-contained: needs only <stdint.h>, <stddef.h>, memcpy and memset, so a
 * kernel can include it too.
 *
 * in and out must be the same pointer or not overlap at all. A partial overlap
 * such as out = in + 8 gives a wrong ciphertext and reports no error.
 *
 * The key schedule is wiped, but at -O0 copies of the hash key and of the last
 * round key stay on the dead stack.
 *
 * Two backends give the same bytes:
 *   hardware  ARMv8 AES + PMULL, or x86_64 AES-NI + PCLMULQDQ. Compiled with
 *             per-function target attributes, used only when the CPU has them.
 *   portable  bitsliced AES (four blocks in eight 64-bit words) and a
 *             carry-less multiply built from integer multiplies. No table is
 *             indexed by, and no branch depends on, key, data, H or the tag.
 *             Assumes a 64-bit integer multiply takes the same time for all
 *             operands, which holds for every 64-bit CPU we target.
 *
 * Define SPL_AES_GCM_PORTABLE_ONLY where vector registers may not be used
 * (kernel code). It is implied when the compiler targets a CPU without them.
 */
/* Define SPL_AES_SBOX_ONLY before including this header to pull in only the
 * table-free constant-time Boyar-Peralta bitsliced AES S-box helpers without
 * the AES-256-GCM implementation. */
#ifndef SPL_RUNTIME_AES_SBOX_DEFINED
#define SPL_RUNTIME_AES_SBOX_DEFINED

#include <stdint.h>

/* 8x8 bit transpose of each byte column: bytes of q[0..7] <-> bit planes. */
static inline void spl_aes_bs_transpose(uint64_t q[8]) {
    static const uint64_t mask[3] = {0x5555555555555555ull, 0x3333333333333333ull, 0x0f0f0f0f0f0f0f0full};
    for (int level = 0; level < 3; level++) {
        int step = 1 << level;
        for (int i = 0; i < 8; i++) {
            if (i & step) continue;
            uint64_t t = ((q[i] >> step) ^ q[i + step]) & mask[level];
            q[i + step] ^= t;
            q[i] ^= t << step;
        }
    }
}

/* The AES S-box as a circuit of Boyar and Peralta, "A depth-16 circuit for the
 * AES S-box" (IACR ePrint 2011/332). x0 and s0 are the most significant bits. */
static inline void spl_aes_bs_sbox(uint64_t q[8]) {
    uint64_t x0 = q[7], x1 = q[6], x2 = q[5], x3 = q[4], x4 = q[3], x5 = q[2], x6 = q[1], x7 = q[0];

    uint64_t y14 = x3 ^ x5, y13 = x0 ^ x6, y9 = x0 ^ x3, y8 = x0 ^ x5;
    uint64_t t0 = x1 ^ x2, y1 = t0 ^ x7, y4 = y1 ^ x3, y12 = y13 ^ y14;
    uint64_t y2 = y1 ^ x0, y5 = y1 ^ x6, y3 = y5 ^ y8, t1 = x4 ^ y12;
    uint64_t y15 = t1 ^ x5, y20 = t1 ^ x1, y6 = y15 ^ x7, y10 = y15 ^ t0;
    uint64_t y11 = y20 ^ y9, y7 = x7 ^ y11, y17 = y10 ^ y11, y19 = y10 ^ y8;
    uint64_t y16 = t0 ^ y11, y21 = y13 ^ y16, y18 = x0 ^ y16;

    uint64_t t2 = y12 & y15, t4 = (y3 & y6) ^ t2, t6 = (y4 & x7) ^ t2;
    uint64_t t7 = y13 & y16, t9 = (y5 & y1) ^ t7, t11 = (y2 & y7) ^ t7;
    uint64_t t12 = y9 & y11, t14 = (y14 & y17) ^ t12, t16 = (y8 & y10) ^ t12;
    uint64_t t21 = t4 ^ t14 ^ y20, t22 = t6 ^ t16 ^ y19, t23 = t9 ^ t14 ^ y21, t24 = t11 ^ t16 ^ y18;

    uint64_t t25 = t21 ^ t22, t26 = t21 & t23, t27 = t24 ^ t26, t29 = (t25 & t27) ^ t22;
    uint64_t t30 = t23 ^ t24, t31 = t22 ^ t26, t33 = (t31 & t30) ^ t24;
    uint64_t t34 = t23 ^ t33, t35 = t27 ^ t33, t36 = t24 & t35, t37 = t36 ^ t34;
    uint64_t t38 = t27 ^ t36, t39 = t29 & t38, t40 = t25 ^ t39;
    uint64_t t41 = t40 ^ t37, t42 = t29 ^ t33, t43 = t29 ^ t40, t44 = t33 ^ t37, t45 = t42 ^ t41;

    uint64_t z0 = t44 & y15, z1 = t37 & y6, z2 = t33 & x7, z3 = t43 & y16, z4 = t40 & y1, z5 = t29 & y7;
    uint64_t z6 = t42 & y11, z7 = t45 & y17, z8 = t41 & y10, z9 = t44 & y12, z10 = t37 & y3, z11 = t33 & y4;
    uint64_t z12 = t43 & y13, z13 = t40 & y5, z14 = t29 & y2, z15 = t42 & y9, z16 = t45 & y14, z17 = t41 & y8;

    uint64_t t46 = z15 ^ z16, t47 = z10 ^ z11, t48 = z5 ^ z13, t49 = z9 ^ z10, t50 = z2 ^ z12, t51 = z2 ^ z5;
    uint64_t t52 = z7 ^ z8, t53 = z0 ^ z3, t54 = z6 ^ z7, t55 = z16 ^ z17, t56 = z12 ^ t48, t57 = t50 ^ t53;
    uint64_t t58 = z4 ^ t46, t59 = z3 ^ t54, t60 = t46 ^ t57, t61 = z14 ^ t57, t62 = t52 ^ t58, t63 = t49 ^ t58;
    uint64_t t64 = z4 ^ t59, t65 = t61 ^ t62, t66 = z1 ^ t63, t67 = t64 ^ t65;

    uint64_t s3 = t53 ^ t66;
    q[7] = t59 ^ t63;
    q[6] = t64 ^ ~s3;
    q[5] = t55 ^ ~t67;
    q[4] = s3;
    q[3] = t51 ^ t66;
    q[2] = t47 ^ t65;
    q[1] = t56 ^ ~t62;
    q[0] = t48 ^ ~t60;
}

/* Constant-time table-free AES SubBytes on a 16-byte state in place. */
static inline void spl_aes_ct_sub_bytes16(uint8_t s[16]) {
    uint64_t q[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    for (int i = 0; i < 8; i++) {
        q[0] |= (uint64_t)s[i] << (8 * i);
        q[1] |= (uint64_t)s[8 + i] << (8 * i);
    }
    spl_aes_bs_transpose(q);
    spl_aes_bs_sbox(q);
    spl_aes_bs_transpose(q);
    for (int i = 0; i < 8; i++) {
        s[i] = (uint8_t)(q[0] >> (8 * i));
        s[8 + i] = (uint8_t)(q[1] >> (8 * i));
    }
}

/* Constant-time table-free AES S-box on four bytes packed little-endian. */
static inline uint32_t spl_aes_ct_sbox_word4(uint32_t w) {
    uint64_t q[8] = {(uint64_t)w, 0, 0, 0, 0, 0, 0, 0};
    spl_aes_bs_transpose(q);
    spl_aes_bs_sbox(q);
    spl_aes_bs_transpose(q);
    return (uint32_t)q[0];
}

/* Branchless constant-time GF(2^8) doubling modulo x^8 + x^4 + x^3 + x + 1. */
static inline uint8_t spl_aes_ct_xtime(uint8_t b) {
    uint8_t hi_mask = (uint8_t)-(uint8_t)(b >> 7);
    return (uint8_t)((uint8_t)(b << 1) ^ (uint8_t)(0x1Bu & hi_mask));
}

#endif /* SPL_RUNTIME_AES_SBOX_DEFINED */

#if !defined(SPL_AES_SBOX_ONLY) && !defined(SPL_RUNTIME_AES256_GCM_CORE_IMPL_H)
#define SPL_RUNTIME_AES256_GCM_CORE_IMPL_H

#include <stddef.h>

#if !defined(SPL_AES_GCM_PORTABLE_ONLY)
#  if (defined(__aarch64__) || defined(_M_ARM64)) && defined(__clang__) && defined(__ARM_NEON) && !defined(__AARCH64EB__) && \
      (__clang_major__ >= 16 || defined(__ARM_FEATURE_AES))
#    define SPL_AES_GCM_ARM 1
#    include <arm_neon.h>
#    define SPL_AES_GCM_HW_TARGET __attribute__((target("aes")))
#    if defined(__linux__)
extern unsigned long getauxval(unsigned long type);
#    elif defined(__FreeBSD__)
extern int elf_aux_info(int aux, void* buf, int buflen);
#    elif defined(_WIN32)
__declspec(dllimport) int __stdcall IsProcessorFeaturePresent(unsigned long feature);
#    endif
#  elif (defined(__x86_64__) && defined(__SSE2__)) || defined(_M_X64)
#    define SPL_AES_GCM_X86 1
#    include <wmmintrin.h>
#    if defined(_MSC_VER) && !defined(__clang__)
#      include <intrin.h>
#      define SPL_AES_GCM_HW_TARGET
#    else
#      include <cpuid.h>
#      define SPL_AES_GCM_HW_TARGET __attribute__((target("aes,pclmul")))
#    endif
#  endif
#endif

#if defined(__clang__) || defined(__GNUC__)
#define SPL_GCM_COPY __builtin_memcpy
#else
#include <string.h>
#define SPL_GCM_COPY memcpy
#endif

#define SPL_AES256_ROUNDS 14
#define SPL_AES_GCM_OK 0
#define SPL_AES_GCM_TOO_LONG (-1)
#define SPL_AES_GCM_TAG_MISMATCH (-2)

/* memset followed by a barrier: the compiler must assume that the memory is
 * read, so it keeps the wipe. */
static void spl_gcm_wipe(void* ptr, size_t len) {
#if defined(__clang__) || defined(__GNUC__)
    __builtin_memset(ptr, 0, len);
    __asm__ __volatile__("" : : "r"(ptr) : "memory");
#else
    volatile uint8_t* p = (volatile uint8_t*)ptr;
    while (len--) *p++ = 0;
#endif
}

/* 1 when all bytes are equal. The compiler must not know the value that is
 * tested: otherwise, where there are no vector registers, it leaves the loop at
 * the first differing byte, and a tag can be found byte by byte by timing. */
static int spl_gcm_equal(const uint8_t* a, const uint8_t* b, size_t len) {
    unsigned diff = 0;
    for (size_t i = 0; i < len; i++) diff |= (unsigned)(a[i] ^ b[i]);
#if defined(__clang__) || defined(__GNUC__)
    __asm__ __volatile__("" : "+r"(diff));
    return diff == 0;
#else
    volatile unsigned opaque = diff;
    return opaque == 0;
#endif
}

static uint32_t spl_gcm_le32(const uint8_t* p) {
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static void spl_gcm_put_le32(uint8_t* p, uint32_t v) {
    for (int i = 0; i < 4; i++) p[i] = (uint8_t)(v >> (8 * i));
}

static uint64_t spl_gcm_be64(const uint8_t* p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v = v << 8 | p[i];
    return v;
}

static void spl_gcm_put_be64(uint8_t* p, uint64_t v) {
    for (int i = 0; i < 8; i++) p[i] = (uint8_t)(v >> (56 - 8 * i));
}

/* ---------------------------------------------------------------- bitsliced AES
 *
 * q[i] holds bit i of 64 state bytes. The byte in row r, column c of block b is
 * at bit 16r + 4c + b, so ShiftRows rotates each 16-bit lane and MixColumns
 * rotates the whole word.
 */

/* Spread the four bytes of x to the even bytes of the result, and back. */
static uint64_t spl_aes_bs_spread(uint32_t x) {
    uint64_t v = x;
    v = (v | v << 16) & 0x0000ffff0000ffffull;
    return (v | v << 8) & 0x00ff00ff00ff00ffull;
}

static uint32_t spl_aes_bs_gather(uint64_t v) {
    v &= 0x00ff00ff00ff00ffull;
    v = (v | v >> 8) & 0x0000ffff0000ffffull;
    return (uint32_t)(v | v >> 16);
}

static void spl_aes_bs_load(uint64_t q[8], const uint8_t blocks[64]) {
    for (int b = 0; b < 4; b++) {
        const uint8_t* p = blocks + 16 * b;
        q[b] = spl_aes_bs_spread(spl_gcm_le32(p)) | spl_aes_bs_spread(spl_gcm_le32(p + 8)) << 8;
        q[b + 4] = spl_aes_bs_spread(spl_gcm_le32(p + 4)) | spl_aes_bs_spread(spl_gcm_le32(p + 12)) << 8;
    }
    spl_aes_bs_transpose(q);
}

static void spl_aes_bs_store(uint8_t blocks[64], uint64_t q[8]) {
    spl_aes_bs_transpose(q);
    for (int b = 0; b < 4; b++) {
        uint8_t* p = blocks + 16 * b;
        spl_gcm_put_le32(p, spl_aes_bs_gather(q[b]));
        spl_gcm_put_le32(p + 4, spl_aes_bs_gather(q[b + 4]));
        spl_gcm_put_le32(p + 8, spl_aes_bs_gather(q[b] >> 8));
        spl_gcm_put_le32(p + 12, spl_aes_bs_gather(q[b + 4] >> 8));
    }
}

static void spl_aes_bs_shift_rows(uint64_t q[8]) {
    for (int i = 0; i < 8; i++) {
        uint64_t x = q[i];
        q[i] = (x & 0x000000000000ffffull) |
               (x & 0x00000000fff00000ull) >> 4 | (x & 0x00000000000f0000ull) << 12 |
               (x & 0x0000ff0000000000ull) >> 8 | (x & 0x000000ff00000000ull) << 8 |
               (x & 0xf000000000000000ull) >> 12 | (x & 0x0fff000000000000ull) << 4;
    }
}

static uint64_t spl_gcm_rotr64(uint64_t x, int n) { return x >> n | x << (64 - n); }

static void spl_aes_bs_mix_columns(uint64_t q[8]) {
    uint64_t next[8], sum[8];
    for (int i = 0; i < 8; i++) {
        next[i] = spl_gcm_rotr64(q[i], 16);
        sum[i] = q[i] ^ next[i];
    }
    for (int i = 0; i < 8; i++) {
        uint64_t doubled = (i > 0 ? sum[i - 1] : 0) ^ ((0x1b >> i & 1) ? sum[7] : 0); /* public index */
        q[i] = doubled ^ next[i] ^ spl_gcm_rotr64(sum[i], 32);
    }
}

typedef struct {
    uint8_t bytes[16 * (SPL_AES256_ROUNDS + 1)];
} SplAes256Schedule;

typedef struct {
    uint64_t planes[SPL_AES256_ROUNDS + 1][8];
} SplAes256SlicedSchedule;

static void spl_aes256_schedule(SplAes256Schedule* ks, const uint8_t key[32]) {
    uint8_t* w = ks->bytes;
    uint64_t q[8];
    SPL_GCM_COPY(w, key, 32u);
    uint32_t rcon = 1u;
    for (int i = 8; i < 4 * (SPL_AES256_ROUNDS + 1); i++) {
        uint32_t t = spl_gcm_le32(w + 4 * (i - 1));
        if (i % 4 == 0) {
            q[0] = t;
            for (int j = 1; j < 8; j++) q[j] = 0;
            spl_aes_bs_transpose(q);
            spl_aes_bs_sbox(q);
            spl_aes_bs_transpose(q);
            t = (uint32_t)q[0];
            if (i % 8 == 0) {
                t = (t >> 8 | t << 24) ^ rcon;
                rcon <<= 1;
            }
        }
        spl_gcm_put_le32(w + 4 * i, t ^ spl_gcm_le32(w + 4 * (i - 8)));
    }
    spl_gcm_wipe(q, sizeof(q));
}

static void spl_aes256_slice_schedule(SplAes256SlicedSchedule* sliced, const SplAes256Schedule* ks) {
    uint8_t four[64];
    for (int r = 0; r <= SPL_AES256_ROUNDS; r++) {
        for (int b = 0; b < 4; b++) SPL_GCM_COPY(four + 16 * b, ks->bytes + 16 * r, 16u);
        spl_aes_bs_load(sliced->planes[r], four);
    }
    spl_gcm_wipe(four, sizeof(four));
}

static void spl_aes256_encrypt4_portable(const SplAes256SlicedSchedule* ks, uint8_t blocks[64]) {
    uint64_t q[8];
    spl_aes_bs_load(q, blocks);
    for (int i = 0; i < 8; i++) q[i] ^= ks->planes[0][i];
    for (int r = 1; r <= SPL_AES256_ROUNDS; r++) {
        spl_aes_bs_sbox(q);
        spl_aes_bs_shift_rows(q);
        if (r < SPL_AES256_ROUNDS) spl_aes_bs_mix_columns(q);
        for (int i = 0; i < 8; i++) q[i] ^= ks->planes[r][i];
    }
    spl_aes_bs_store(blocks, q);
    spl_gcm_wipe(q, sizeof(q));
}

/* ----------------------------------------------------------------------- GHASH */

typedef struct {
    uint64_t hi, lo; /* bit 63 of hi is the coefficient of x^0 */
} SplGhash;

/* Reduce the 256-bit carry-less product v3:v2:v1:v0 of two bit-reflected
 * elements modulo x^128 + x^7 + x^2 + x + 1. */
static SplGhash spl_ghash_reduce(uint64_t v0, uint64_t v1, uint64_t v2, uint64_t v3) {
    SplGhash y;
    v3 = v3 << 1 | v2 >> 63;
    v2 = v2 << 1 | v1 >> 63;
    v1 = v1 << 1 | v0 >> 63;
    v0 = v0 << 1;
    v2 ^= v0 ^ v0 >> 1 ^ v0 >> 2 ^ v0 >> 7;
    v1 ^= v0 << 63 ^ v0 << 62 ^ v0 << 57;
    v3 ^= v1 ^ v1 >> 1 ^ v1 >> 2 ^ v1 >> 7;
    v2 ^= v1 << 63 ^ v1 << 62 ^ v1 << 57;
    y.hi = v3;
    y.lo = v2;
    return y;
}

/* Low 64 bits of the carry-less product. Each factor is split into four words
 * with three zero bits between data bits, which absorb the integer carries. */
static uint64_t spl_ghash_clmul_lo(uint64_t x, uint64_t y) {
    const uint64_t m = 0x1111111111111111ull;
    uint64_t x0 = x & m, x1 = x & m << 1, x2 = x & m << 2, x3 = x & m << 3;
    uint64_t y0 = y & m, y1 = y & m << 1, y2 = y & m << 2, y3 = y & m << 3;
    uint64_t z0 = x0 * y0 ^ x1 * y3 ^ x2 * y2 ^ x3 * y1;
    uint64_t z1 = x0 * y1 ^ x1 * y0 ^ x2 * y3 ^ x3 * y2;
    uint64_t z2 = x0 * y2 ^ x1 * y1 ^ x2 * y0 ^ x3 * y3;
    uint64_t z3 = x0 * y3 ^ x1 * y2 ^ x2 * y1 ^ x3 * y0;
    return (z0 & m) | (z1 & m << 1) | (z2 & m << 2) | (z3 & m << 3);
}

static uint64_t spl_gcm_bitrev64(uint64_t x) {
    x = (x & 0x5555555555555555ull) << 1 | (x >> 1 & 0x5555555555555555ull);
    x = (x & 0x3333333333333333ull) << 2 | (x >> 2 & 0x3333333333333333ull);
    x = (x & 0x0f0f0f0f0f0f0f0full) << 4 | (x >> 4 & 0x0f0f0f0f0f0f0f0full);
    x = (x & 0x00ff00ff00ff00ffull) << 8 | (x >> 8 & 0x00ff00ff00ff00ffull);
    x = (x & 0x0000ffff0000ffffull) << 16 | (x >> 16 & 0x0000ffff0000ffffull);
    return x << 32 | x >> 32;
}

static SplGhash spl_ghash_mul_portable(SplGhash y, SplGhash h) {
    uint64_t ym = y.hi ^ y.lo, hm = h.hi ^ h.lo;
    uint64_t hr = spl_gcm_bitrev64(h.hi), lr = spl_gcm_bitrev64(h.lo);
    uint64_t yhr = spl_gcm_bitrev64(y.hi), ylr = spl_gcm_bitrev64(y.lo);
    uint64_t lo0 = spl_ghash_clmul_lo(y.lo, h.lo);
    uint64_t hi0 = spl_ghash_clmul_lo(y.hi, h.hi);
    uint64_t mid0 = spl_ghash_clmul_lo(ym, hm) ^ lo0 ^ hi0;
    /* the high halves are the low halves of the reversed product */
    uint64_t lo1 = spl_ghash_clmul_lo(ylr, lr);
    uint64_t hi1 = spl_ghash_clmul_lo(yhr, hr);
    uint64_t mid1 = spl_ghash_clmul_lo(ylr ^ yhr, lr ^ hr) ^ lo1 ^ hi1;
    lo1 = spl_gcm_bitrev64(lo1) >> 1;
    hi1 = spl_gcm_bitrev64(hi1) >> 1;
    mid1 = spl_gcm_bitrev64(mid1) >> 1;
    return spl_ghash_reduce(lo0, lo1 ^ mid0, hi0 ^ mid1, hi1);
}

/* Absorb data padded with zeros to whole blocks. */
#define SPL_GHASH_UPDATE_BODY(MUL)                          \
    while (len > 0) {                                       \
        uint8_t last[16] = {0};                             \
        const uint8_t* block = data;                        \
        size_t n = len < 16u ? len : 16u;                   \
        if (n < 16u) {                                      \
            SPL_GCM_COPY(last, data, n);                \
            block = last;                                   \
        }                                                   \
        y.hi ^= spl_gcm_be64(block);                        \
        y.lo ^= spl_gcm_be64(block + 8);                    \
        y = MUL(y, h);                                      \
        data += n;                                          \
        len -= n;                                           \
    }                                                       \
    return y;

static SplGhash spl_ghash_update_portable(SplGhash y, SplGhash h, const uint8_t* data, size_t len) {
    SPL_GHASH_UPDATE_BODY(spl_ghash_mul_portable)
}

/* -------------------------------------------------------------------- hardware */

#if defined(SPL_AES_GCM_ARM) || defined(SPL_AES_GCM_X86)
#define SPL_AES_GCM_HAS_HW 1
#define SPL_AES_GCM_HW_BLOCKS 8

#if defined(SPL_AES_GCM_ARM)
SPL_AES_GCM_HW_TARGET static void spl_gcm_clmul_hw(uint64_t a, uint64_t b, uint64_t* lo, uint64_t* hi) {
    uint64x2_t p = vreinterpretq_u64_p128(vmull_p64((poly64_t)a, (poly64_t)b));
    *lo = vgetq_lane_u64(p, 0);
    *hi = vgetq_lane_u64(p, 1);
}

/* Encrypt eight counter blocks. */
SPL_AES_GCM_HW_TARGET static void spl_aes256_encrypt8_hw(const SplAes256Schedule* ks, uint8_t* blocks) {
    uint8x16_t s0 = vld1q_u8(blocks), s1 = vld1q_u8(blocks + 16);
    uint8x16_t s2 = vld1q_u8(blocks + 32), s3 = vld1q_u8(blocks + 48);
    uint8x16_t s4 = vld1q_u8(blocks + 64), s5 = vld1q_u8(blocks + 80);
    uint8x16_t s6 = vld1q_u8(blocks + 96), s7 = vld1q_u8(blocks + 112);
    uint8x16_t k;
    for (int r = 0; r < SPL_AES256_ROUNDS - 1; r++) {
        k = vld1q_u8(ks->bytes + 16 * r);
        s0 = vaesmcq_u8(vaeseq_u8(s0, k));
        s1 = vaesmcq_u8(vaeseq_u8(s1, k));
        s2 = vaesmcq_u8(vaeseq_u8(s2, k));
        s3 = vaesmcq_u8(vaeseq_u8(s3, k));
        s4 = vaesmcq_u8(vaeseq_u8(s4, k));
        s5 = vaesmcq_u8(vaeseq_u8(s5, k));
        s6 = vaesmcq_u8(vaeseq_u8(s6, k));
        s7 = vaesmcq_u8(vaeseq_u8(s7, k));
    }
    k = vld1q_u8(ks->bytes + 16 * (SPL_AES256_ROUNDS - 1));
    uint8x16_t last = vld1q_u8(ks->bytes + 16 * SPL_AES256_ROUNDS);
    vst1q_u8(blocks, veorq_u8(vaeseq_u8(s0, k), last));
    vst1q_u8(blocks + 16, veorq_u8(vaeseq_u8(s1, k), last));
    vst1q_u8(blocks + 32, veorq_u8(vaeseq_u8(s2, k), last));
    vst1q_u8(blocks + 48, veorq_u8(vaeseq_u8(s3, k), last));
    vst1q_u8(blocks + 64, veorq_u8(vaeseq_u8(s4, k), last));
    vst1q_u8(blocks + 80, veorq_u8(vaeseq_u8(s5, k), last));
    vst1q_u8(blocks + 96, veorq_u8(vaeseq_u8(s6, k), last));
    vst1q_u8(blocks + 112, veorq_u8(vaeseq_u8(s7, k), last));
}

static int spl_aes_gcm_detect_hw(void) {
#if defined(__linux__)
    unsigned long caps = getauxval(16); /* AT_HWCAP: AES is bit 3, PMULL bit 4 */
    return (caps >> 3 & 1ul) && (caps >> 4 & 1ul);
#elif defined(__FreeBSD__)
    unsigned long caps = 0;
    if (elf_aux_info(25, &caps, (int)sizeof(caps)) != 0) return 0; /* AT_HWCAP */
    return (caps >> 3 & 1ul) && (caps >> 4 & 1ul);
#elif defined(__APPLE__)
    return 1; /* every arm64 Mac and iPhone has both */
#elif defined(_WIN32)
    return IsProcessorFeaturePresent(30) != 0; /* PF_ARM_V8_CRYPTO_INSTRUCTIONS_AVAILABLE */
#else
    return 0;
#endif
}
#else /* SPL_AES_GCM_X86 */
SPL_AES_GCM_HW_TARGET static void spl_gcm_clmul_hw(uint64_t a, uint64_t b, uint64_t* lo, uint64_t* hi) {
    __m128i p = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a), _mm_cvtsi64_si128((long long)b), 0x00);
    *lo = (uint64_t)_mm_cvtsi128_si64(p);
    *hi = (uint64_t)_mm_cvtsi128_si64(_mm_unpackhi_epi64(p, p));
}

/* Encrypt eight counter blocks. */
SPL_AES_GCM_HW_TARGET static void spl_aes256_encrypt8_hw(const SplAes256Schedule* ks, uint8_t* blocks) {
    __m128i* p = (__m128i*)blocks;
    const __m128i* rk = (const __m128i*)ks->bytes;
    __m128i k = _mm_loadu_si128(rk);
    __m128i s0 = _mm_xor_si128(_mm_loadu_si128(p), k), s1 = _mm_xor_si128(_mm_loadu_si128(p + 1), k);
    __m128i s2 = _mm_xor_si128(_mm_loadu_si128(p + 2), k), s3 = _mm_xor_si128(_mm_loadu_si128(p + 3), k);
    __m128i s4 = _mm_xor_si128(_mm_loadu_si128(p + 4), k), s5 = _mm_xor_si128(_mm_loadu_si128(p + 5), k);
    __m128i s6 = _mm_xor_si128(_mm_loadu_si128(p + 6), k), s7 = _mm_xor_si128(_mm_loadu_si128(p + 7), k);
    for (int r = 1; r < SPL_AES256_ROUNDS; r++) {
        k = _mm_loadu_si128(rk + r);
        s0 = _mm_aesenc_si128(s0, k);
        s1 = _mm_aesenc_si128(s1, k);
        s2 = _mm_aesenc_si128(s2, k);
        s3 = _mm_aesenc_si128(s3, k);
        s4 = _mm_aesenc_si128(s4, k);
        s5 = _mm_aesenc_si128(s5, k);
        s6 = _mm_aesenc_si128(s6, k);
        s7 = _mm_aesenc_si128(s7, k);
    }
    k = _mm_loadu_si128(rk + SPL_AES256_ROUNDS);
    _mm_storeu_si128(p, _mm_aesenclast_si128(s0, k));
    _mm_storeu_si128(p + 1, _mm_aesenclast_si128(s1, k));
    _mm_storeu_si128(p + 2, _mm_aesenclast_si128(s2, k));
    _mm_storeu_si128(p + 3, _mm_aesenclast_si128(s3, k));
    _mm_storeu_si128(p + 4, _mm_aesenclast_si128(s4, k));
    _mm_storeu_si128(p + 5, _mm_aesenclast_si128(s5, k));
    _mm_storeu_si128(p + 6, _mm_aesenclast_si128(s6, k));
    _mm_storeu_si128(p + 7, _mm_aesenclast_si128(s7, k));
}

static int spl_aes_gcm_detect_hw(void) {
    /* CPUID.1:ECX: PCLMULQDQ is bit 1, AES bit 25 */
#if defined(_MSC_VER) && !defined(__clang__)
    int regs[4];
    __cpuid(regs, 1);
    unsigned int ecx = (unsigned int)regs[2];
#else
    unsigned int eax, ebx, ecx, edx;
    if (!__get_cpuid(1, &eax, &ebx, &ecx, &edx)) return 0;
#endif
    return (ecx >> 1 & 1u) && (ecx >> 25 & 1u);
}
#endif

SPL_AES_GCM_HW_TARGET static SplGhash spl_ghash_mul_hw(SplGhash y, SplGhash h) {
    uint64_t lo0, lo1, hi0, hi1, mid0, mid1;
    spl_gcm_clmul_hw(y.lo, h.lo, &lo0, &lo1);
    spl_gcm_clmul_hw(y.hi, h.hi, &hi0, &hi1);
    spl_gcm_clmul_hw(y.lo ^ y.hi, h.lo ^ h.hi, &mid0, &mid1);
    return spl_ghash_reduce(lo0, lo1 ^ mid0 ^ lo0 ^ hi0, hi0 ^ mid1 ^ lo1 ^ hi1, hi1);
}

SPL_AES_GCM_HW_TARGET static SplGhash spl_ghash_update_hw(SplGhash y, SplGhash h, const uint8_t* data, size_t len) {
    SPL_GHASH_UPDATE_BODY(spl_ghash_mul_hw)
}
#endif /* hardware */

/* Whether the hardware backend is compiled in and this CPU can run it. */
static int spl_aes_gcm_hw_available(void) {
#if defined(SPL_AES_GCM_HAS_HW)
    /* 0 unknown, 1 no, 2 yes. Every thread computes the same value. */
    static volatile int state = 0;
    int known = state;
    if (known == 0) {
        known = spl_aes_gcm_detect_hw() ? 2 : 1;
        state = known;
    }
    return known == 2;
#else
    return 0;
#endif
}

/* ------------------------------------------------------------------------- GCM */

typedef struct {
    int hw;
    SplAes256Schedule schedule;
    SplAes256SlicedSchedule sliced; /* portable backend only */
    SplGhash h;
    uint8_t tag_mask[16];
    uint8_t nonce[12];
} SplAes256Gcm;

/* Keystream blocks for counters counter .. counter + 7. */
static void spl_gcm_keystream(const SplAes256Gcm* gcm, uint32_t counter, uint8_t stream[128]) {
    for (uint32_t i = 0; i < 8u; i++) {
        uint32_t c = counter + i;
        uint8_t* block = stream + 16u * i;
        SPL_GCM_COPY(block, gcm->nonce, 12u);
        for (int j = 0; j < 4; j++) block[12 + j] = (uint8_t)(c >> (24 - 8 * j));
    }
#if defined(SPL_AES_GCM_HAS_HW)
    if (gcm->hw) {
        spl_aes256_encrypt8_hw(&gcm->schedule, stream);
        return;
    }
#endif
    spl_aes256_encrypt4_portable(&gcm->sliced, stream);
    spl_aes256_encrypt4_portable(&gcm->sliced, stream + 64);
}

static void spl_gcm_init(SplAes256Gcm* gcm, int hw, const uint8_t key[32], const uint8_t nonce[12]) {
    uint8_t stream[128] = {0};
    gcm->hw = hw && spl_aes_gcm_hw_available();
    spl_aes256_schedule(&gcm->schedule, key);
#if defined(SPL_AES_GCM_HAS_HW)
    if (gcm->hw) {
        spl_aes256_encrypt8_hw(&gcm->schedule, stream);
    } else
#endif
    {
        spl_aes256_slice_schedule(&gcm->sliced, &gcm->schedule);
        spl_aes256_encrypt4_portable(&gcm->sliced, stream);
    }
    gcm->h.hi = spl_gcm_be64(stream);
    gcm->h.lo = spl_gcm_be64(stream + 8);
    SPL_GCM_COPY(gcm->nonce, nonce, 12u);
    spl_gcm_keystream(gcm, 1u, stream);
    SPL_GCM_COPY(gcm->tag_mask, stream, 16u);
    spl_gcm_wipe(stream, sizeof(stream));
}

/* CTR mode from counter 2. in and out may be the same buffer. */
static void spl_gcm_crypt(const SplAes256Gcm* gcm, const uint8_t* in, size_t len, uint8_t* out) {
    uint8_t stream[128];
    uint32_t counter = 2u;
    while (len > 0) {
        size_t n = len < sizeof(stream) ? len : sizeof(stream);
        spl_gcm_keystream(gcm, counter, stream);
        for (size_t i = 0; i < n; i++) out[i] = in[i] ^ stream[i];
        counter += 8u;
        in += n;
        out += n;
        len -= n;
    }
    spl_gcm_wipe(stream, sizeof(stream));
}

static SplGhash spl_gcm_absorb(const SplAes256Gcm* gcm, SplGhash y, const uint8_t* data, size_t len) {
#if defined(SPL_AES_GCM_HAS_HW)
    if (gcm->hw) return spl_ghash_update_hw(y, gcm->h, data, len);
#endif
    return spl_ghash_update_portable(y, gcm->h, data, len);
}

static void spl_gcm_tag(
    const SplAes256Gcm* gcm, const uint8_t* aad, size_t aad_len, const uint8_t* ct, size_t ct_len, uint8_t tag[16]
) {
    uint8_t lengths[16];
    SplGhash y = {0, 0};
    y = spl_gcm_absorb(gcm, y, aad, aad_len);
    y = spl_gcm_absorb(gcm, y, ct, ct_len);
    spl_gcm_put_be64(lengths, (uint64_t)aad_len * 8u);
    spl_gcm_put_be64(lengths + 8, (uint64_t)ct_len * 8u);
    y = spl_gcm_absorb(gcm, y, lengths, 16u);
    spl_gcm_put_be64(tag, y.hi);
    spl_gcm_put_be64(tag + 8, y.lo);
    for (int i = 0; i < 16; i++) tag[i] ^= gcm->tag_mask[i];
    spl_gcm_wipe(&y, sizeof(y));
}

/* SP 800-38D 5.2.1.1: at most 2^39 - 256 bits of data and 2^64 - 1 of AAD. */
static int spl_gcm_lengths_ok(size_t aad_len, size_t len) {
    return (uint64_t)len <= (1ull << 36) - 32u && (uint64_t)aad_len <= (1ull << 61) - 1u;
}

/* hw = 0 forces the portable backend. in and out may be the same buffer. */
static int spl_aes256_gcm_seal(
    int hw, const uint8_t key[32], const uint8_t nonce[12],
    const uint8_t* aad, size_t aad_len, const uint8_t* in, size_t len, uint8_t* out, uint8_t tag[16]
) {
    SplAes256Gcm gcm;
    if (!spl_gcm_lengths_ok(aad_len, len)) return SPL_AES_GCM_TOO_LONG;
    spl_gcm_init(&gcm, hw, key, nonce);
    spl_gcm_crypt(&gcm, in, len, out);
    spl_gcm_tag(&gcm, aad, aad_len, out, len, tag);
    spl_gcm_wipe(&gcm, sizeof(gcm));
    return SPL_AES_GCM_OK;
}

/* Checks the tag before it decrypts: out is not written when the tag is wrong. */
static int spl_aes256_gcm_open(
    int hw, const uint8_t key[32], const uint8_t nonce[12],
    const uint8_t* aad, size_t aad_len, const uint8_t* in, size_t len, const uint8_t tag[16], uint8_t* out
) {
    SplAes256Gcm gcm;
    uint8_t expected[16];
    int ok;
    if (!spl_gcm_lengths_ok(aad_len, len)) return SPL_AES_GCM_TOO_LONG;
    spl_gcm_init(&gcm, hw, key, nonce);
    spl_gcm_tag(&gcm, aad, aad_len, in, len, expected);
    ok = spl_gcm_equal(expected, tag, 16u);
    spl_gcm_wipe(expected, sizeof(expected));
    if (ok) spl_gcm_crypt(&gcm, in, len, out);
    spl_gcm_wipe(&gcm, sizeof(gcm));
    return ok ? SPL_AES_GCM_OK : SPL_AES_GCM_TAG_MISMATCH;
}

#endif /* SPL_RUNTIME_AES256_GCM_CORE_IMPL_H */
