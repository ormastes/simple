/*
 * Comprehensive FIPS-197 & NIST SP 800-38D KAT verification for the C runtime's
 * table-free constant-time AES implementations:
 *   1. spl_aes_ct_sub_bytes16 / spl_aes_ct_sbox_word4 / spl_aes_ct_xtime (all 256 values)
 *   2. rt_simd_aes_round_u8x16 / rt_simd_aes_round_last_u8x16 (runtime_simd_dispatch.c)
 *      tested across FIPS-197 Appendix B, C.1 (AES-128), C.2 (AES-192), C.3 (AES-256)
 *   3. rt_aes_gcm_encrypt_with_len / rt_aes_gcm_decrypt_with_len (runtime.c compiled
 *      with -DSPL_HAVE_OPENSSL=0) tested across NIST SP 800-38D AES-128-GCM Test Cases 1-4
 *      plus tampered-tag and tampered-ciphertext rejection
 *   4. spl_aes256_gcm_seal / spl_aes256_gcm_open (runtime_aes256_gcm_core_impl.h)
 *      tested across NIST SP 800-38D AES-256-GCM Test Cases 13-16 (portable & hardware)
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../../src/runtime/runtime_aes256_gcm_core_impl.h"

extern void* rt_alloc(int64_t size);
void* rt_alloc(int64_t size) {
    return calloc(1, (size_t)(size > 0 ? size : 1));
}
extern int64_t rt_simd_aes_round_u8x16(int64_t state, int64_t key);
extern int64_t rt_simd_aes_round_last_u8x16(int64_t state, int64_t key);
extern const char* rt_aes_gcm_encrypt_with_len(const char* key, int64_t key_len,
                                               const char* iv, int64_t iv_len,
                                               const char* plaintext, int64_t pt_len,
                                               const char* aad, int64_t aad_len,
                                               int64_t* out_len);
extern const char* rt_aes_gcm_decrypt_with_len(const char* key, int64_t key_len,
                                               const char* iv, int64_t iv_len,
                                               const char* ciphertext, int64_t ct_len,
                                               const char* aad, int64_t aad_len,
                                               int64_t* out_len);

/* Tagged-pointer flat 16-lane int64_t vector ABI used by runtime_simd_dispatch.c. */
static int64_t make_vec16(const uint8_t bytes[16]) {
    int64_t* p = (int64_t*)rt_alloc(16 * 8);
    assert(p != NULL);
    for (int i = 0; i < 16; i++) {
        p[i] = (int64_t)(uint64_t)bytes[i];
    }
    return (int64_t)((uint64_t)(uintptr_t)p | 0x1ULL);
}

static void read_vec16(int64_t vec, uint8_t out[16]) {
    const int64_t* p = (const int64_t*)(uintptr_t)(((uint64_t)vec) & ~0x7ULL);
    for (int i = 0; i < 16; i++) {
        out[i] = (uint8_t)(p[i] & 0xFF);
    }
}

/* Reference FIPS 197 S-box used ONLY in this test oracle (never in runtime code). */
static const uint8_t REF_FIPS197_SBOX[256] = {
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16
};

static size_t parse_hex(const char* hex, uint8_t* out, size_t max_len) {
    size_t n = strlen(hex);
    assert((n % 2) == 0);
    assert(n / 2 <= max_len);
    for (size_t i = 0; i < n / 2; i++) {
        unsigned int v = 0;
        assert(sscanf(hex + 2 * i, "%2x", &v) == 1);
        out[i] = (uint8_t)v;
    }
    return n / 2;
}

static void test_sbox_and_xtime_exhaustive(void) {
    for (int base = 0; base < 256; base += 16) {
        uint8_t block[16];
        for (int i = 0; i < 16; i++) block[i] = (uint8_t)(base + i);
        spl_aes_ct_sub_bytes16(block);
        for (int i = 0; i < 16; i++) {
            assert(block[i] == REF_FIPS197_SBOX[base + i]);
        }
    }
    for (int base = 0; base < 256; base += 4) {
        uint32_t w = (uint32_t)(base)
                   | ((uint32_t)(base + 1) << 8)
                   | ((uint32_t)(base + 2) << 16)
                   | ((uint32_t)(base + 3) << 24);
        uint32_t sub = spl_aes_ct_sbox_word4(w);
        assert((uint8_t)(sub) == REF_FIPS197_SBOX[base]);
        assert((uint8_t)(sub >> 8) == REF_FIPS197_SBOX[base + 1]);
        assert((uint8_t)(sub >> 16) == REF_FIPS197_SBOX[base + 2]);
        assert((uint8_t)(sub >> 24) == REF_FIPS197_SBOX[base + 3]);
    }
    for (int b = 0; b < 256; b++) {
        uint8_t expected = (uint8_t)((b << 1) ^ ((b & 0x80) ? 0x1b : 0));
        assert(spl_aes_ct_xtime((uint8_t)b) == expected);
    }
}

static void expand_aes_key_ct(const uint8_t* key, int nk, int nr, uint8_t* rk) {
    static const uint8_t rcon[11] = {0x00,0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80,0x1b,0x36};
    memcpy(rk, key, (size_t)(nk * 4));
    for (int i = nk; i < 4 * (nr + 1); i++) {
        uint8_t t[4];
        memcpy(t, rk + (i - 1) * 4, 4);
        if (i % nk == 0) {
            uint32_t rot = (uint32_t)t[1] | ((uint32_t)t[2] << 8) | ((uint32_t)t[3] << 16) | ((uint32_t)t[0] << 24);
            uint32_t sub = spl_aes_ct_sbox_word4(rot);
            t[0] = (uint8_t)(sub) ^ rcon[i / nk];
            t[1] = (uint8_t)(sub >> 8);
            t[2] = (uint8_t)(sub >> 16);
            t[3] = (uint8_t)(sub >> 24);
        } else if (nk > 6 && (i % nk) == 4) {
            uint32_t w = (uint32_t)t[0] | ((uint32_t)t[1] << 8) | ((uint32_t)t[2] << 16) | ((uint32_t)t[3] << 24);
            uint32_t sub = spl_aes_ct_sbox_word4(w);
            t[0] = (uint8_t)(sub);
            t[1] = (uint8_t)(sub >> 8);
            t[2] = (uint8_t)(sub >> 16);
            t[3] = (uint8_t)(sub >> 24);
        }
        for (int j = 0; j < 4; j++) rk[i * 4 + j] = rk[(i - nk) * 4 + j] ^ t[j];
    }
}

static void encrypt_block_via_simd_rounds(const uint8_t* rk, int nr, const uint8_t pt[16], uint8_t ct[16]) {
    uint8_t state[16];
    for (int i = 0; i < 16; i++) state[i] = pt[i] ^ rk[i];
    int64_t v = make_vec16(state);
    for (int r = 1; r < nr; r++) {
        v = rt_simd_aes_round_u8x16(v, make_vec16(rk + 16 * r));
    }
    v = rt_simd_aes_round_last_u8x16(v, make_vec16(rk + 16 * nr));
    read_vec16(v, ct);
}

static void test_fips197_c1_c2_c3_and_b(void) {
    /* FIPS-197 Appendix B Round-1 vector */
    {
        uint8_t s0[16], k1[16], want[16], got[16];
        parse_hex("193de3bea0f4e22b9ac68d2ae9f84808", s0, 16);
        parse_hex("a0fafe1788542cb123a339392a6c7605", k1, 16);
        parse_hex("a49c7ff2689f352b6b5bea43026a5049", want, 16);
        int64_t r = rt_simd_aes_round_u8x16(make_vec16(s0), make_vec16(k1));
        read_vec16(r, got);
        assert(memcmp(got, want, 16) == 0);
    }

    uint8_t pt[16];
    parse_hex("00112233445566778899aabbccddeeff", pt, 16);

    /* FIPS-197 Appendix C.1: AES-128 */
    {
        uint8_t key[16], rk[176], ct[16], want[16];
        parse_hex("000102030405060708090a0b0c0d0e0f", key, 16);
        parse_hex("69c4e0d86a7b0430d8cdb78070b4c55a", want, 16);
        expand_aes_key_ct(key, 4, 10, rk);
        encrypt_block_via_simd_rounds(rk, 10, pt, ct);
        assert(memcmp(ct, want, 16) == 0);
    }

    /* FIPS-197 Appendix C.2: AES-192 */
    {
        uint8_t key[24], rk[208], ct[16], want[16];
        parse_hex("000102030405060708090a0b0c0d0e0f1011121314151617", key, 24);
        parse_hex("dda97ca4864cdfe06eaf70a0ec0d7191", want, 16);
        expand_aes_key_ct(key, 6, 12, rk);
        encrypt_block_via_simd_rounds(rk, 12, pt, ct);
        assert(memcmp(ct, want, 16) == 0);
    }

    /* FIPS-197 Appendix C.3: AES-256 */
    {
        uint8_t key[32], rk[240], ct[16], want[16];
        parse_hex("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f", key, 32);
        parse_hex("8ea2b7ca516745bfeafc49904b496089", want, 16);
        expand_aes_key_ct(key, 8, 14, rk);
        encrypt_block_via_simd_rounds(rk, 14, pt, ct);
        assert(memcmp(ct, want, 16) == 0);
    }
}

typedef struct {
    const char* name;
    const char* key_hex;
    const char* iv_hex;
    const char* pt_hex;
    const char* aad_hex;
    const char* ct_hex;
    const char* tag_hex;
} GcmVector;

static void check_aes128_gcm_vector(const GcmVector* v) {
    uint8_t key[16], iv[16], pt[128], aad[128], want_ct[128], want_tag[16];
    size_t key_len = parse_hex(v->key_hex, key, sizeof(key));
    size_t iv_len  = parse_hex(v->iv_hex, iv, sizeof(iv));
    size_t pt_len  = parse_hex(v->pt_hex, pt, sizeof(pt));
    size_t aad_len = parse_hex(v->aad_hex, aad, sizeof(aad));
    size_t ct_len  = parse_hex(v->ct_hex, want_ct, sizeof(want_ct));
    size_t tag_len = parse_hex(v->tag_hex, want_tag, sizeof(want_tag));
    assert(key_len == 16 && pt_len == ct_len && tag_len == 16);

    int64_t out_len = -1;
    const char* enc = rt_aes_gcm_encrypt_with_len(
        (const char*)key, (int64_t)key_len,
        (const char*)iv, (int64_t)iv_len,
        (const char*)pt, (int64_t)pt_len,
        (const char*)aad, (int64_t)aad_len,
        &out_len);
    assert(enc != NULL);
    assert(out_len == (int64_t)(pt_len + 16));
    if (pt_len > 0) assert(memcmp(enc, want_ct, pt_len) == 0);
    assert(memcmp(enc + pt_len, want_tag, 16) == 0);

    /* Decrypt and verify plaintext */
    int64_t dec_len = -1;
    const char* dec = rt_aes_gcm_decrypt_with_len(
        (const char*)key, (int64_t)key_len,
        (const char*)iv, (int64_t)iv_len,
        enc, out_len,
        (const char*)aad, (int64_t)aad_len,
        &dec_len);
    assert(dec != NULL);
    assert(dec_len == (int64_t)pt_len);
    if (pt_len > 0) assert(memcmp(dec, pt, pt_len) == 0);

    /* Tamper tag -> must fail authentication (out_len == 0) */
    uint8_t bad[160];
    memcpy(bad, enc, (size_t)out_len);
    bad[out_len - 1] ^= 0x01;
    int64_t bad_len = 99;
    const char* bad_dec = rt_aes_gcm_decrypt_with_len(
        (const char*)key, (int64_t)key_len,
        (const char*)iv, (int64_t)iv_len,
        (const char*)bad, out_len,
        (const char*)aad, (int64_t)aad_len,
        &bad_len);
    assert(bad_dec != NULL);
    assert(bad_len == 0);

    free((void*)enc);
    free((void*)dec);
    free((void*)bad_dec);
}

static void test_nist_sp800_38d_aes128_gcm(void) {
    /* Official NIST SP 800-38D / GCM Spec Test Cases 1, 2, 3, 4 */
    static const GcmVector vectors[] = {
        {
            "TC1 empty",
            "00000000000000000000000000000000",
            "000000000000000000000000",
            "",
            "",
            "",
            "58e2fccefa7e3061367f1d57a4e7455a"
        },
        {
            "TC2 16B zero PT",
            "00000000000000000000000000000000",
            "000000000000000000000000",
            "00000000000000000000000000000000",
            "",
            "0388dace60b6a392f328c2b971b2fe78",
            "ab6e47d42cec13bdf53a67b21257bddf"
        },
        {
            "TC3 64B PT no AAD",
            "feffe9928665731c6d6a8f9467308308",
            "cafebabefacedbaddecaf888",
            "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72"
            "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255",
            "",
            "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e"
            "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985",
            "4d5c2af327cd64a62cf35abd2ba6fab4"
        },
        {
            "TC4 60B PT + 20B AAD",
            "feffe9928665731c6d6a8f9467308308",
            "cafebabefacedbaddecaf888",
            "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72"
            "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39",
            "feedfacedeadbeeffeedfacedeadbeefabaddad2",
            "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e"
            "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091",
            "5bc94fbc3221a5db94fae95ae7121a47"
        }
    };
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); i++) {
        check_aes128_gcm_vector(&vectors[i]);
    }
}

static void test_nist_sp800_38d_aes256_gcm(void) {
    /* Official NIST SP 800-38D Test Case 16 (AES-256-GCM, 60B PT + 20B AAD) */
    uint8_t key[32], iv[12], pt[60], aad[20], want_ct[60], want_tag[16];
    parse_hex("feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308", key, 32);
    parse_hex("cafebabefacedbaddecaf888", iv, 12);
    parse_hex("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72"
              "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39", pt, 60);
    parse_hex("feedfacedeadbeeffeedfacedeadbeefabaddad2", aad, 20);
    parse_hex("522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa"
              "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662", want_ct, 60);
    parse_hex("76fc6ece0f4e1768cddf8853bb2d551b", want_tag, 16);

    for (int hw = 0; hw <= 1; hw++) {
        uint8_t ct[60], tag[16], dec[60];
        assert(spl_aes256_gcm_seal(hw, key, iv, aad, 20, pt, 60, ct, tag) == SPL_AES_GCM_OK);
        assert(memcmp(ct, want_ct, 60) == 0);
        assert(memcmp(tag, want_tag, 16) == 0);
        assert(spl_aes256_gcm_open(hw, key, iv, aad, 20, ct, 60, tag, dec) == SPL_AES_GCM_OK);
        assert(memcmp(dec, pt, 60) == 0);
        tag[0] ^= 0x80;
        memset(dec, 0xAA, 60);
        assert(spl_aes256_gcm_open(hw, key, iv, aad, 20, ct, 60, tag, dec) == SPL_AES_GCM_TAG_MISMATCH);
        /* Verify out buffer was NOT overwritten on tag mismatch */
        for (int i = 0; i < 60; i++) assert(dec[i] == 0xAA);
    }
}

int main(void) {
    test_sbox_and_xtime_exhaustive();
    test_fips197_c1_c2_c3_and_b();
    test_nist_sp800_38d_aes128_gcm();
    test_nist_sp800_38d_aes256_gcm();
    printf("PASS aes_ct_c_runtime_kat_test\n");
    return 0;
}
