#include "../../../src/runtime/runtime.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures = 0;

static void check(int cond, const char* label) {
    if (!cond) {
        fprintf(stderr, "FAIL: %s\n", label);
        failures++;
    }
}

static SplArray* make_bytes(const uint8_t* data, size_t len) {
    SplArray* arr = rt_byte_array_new_len((uint64_t)len);
    for (size_t i = 0; i < len; i++) {
        if (!rt_bytes_u8_set(arr, (int64_t)i, (int64_t)data[i])) {
            failures++;
            return arr;
        }
    }
    return arr;
}

static int bytes_eq(int64_t arr_val, const uint8_t* expected, size_t expected_len) {
    SplArray* arr = (SplArray*)(uintptr_t)arr_val;
    if (rt_array_len(arr) != (int64_t)expected_len) return 0;
    for (size_t i = 0; i < expected_len; i++) {
        if (rt_bytes_u8_at(arr, (int64_t)i) != (int64_t)expected[i]) return 0;
    }
    return 1;
}

static void test_ed25519_rfc8032(void) {
    /* RFC 8032 §7.1 TEST 1 (empty message) */
    static const uint8_t pub1[32] = {
        0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7,
        0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
        0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25,
        0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a
    };
    static const uint8_t sig1[64] = {
        0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72,
        0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82, 0x8a,
        0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74,
        0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49, 0x01, 0x55,
        0x5f, 0xb8, 0x82, 0x15, 0x90, 0xa3, 0x3b, 0xac,
        0xc6, 0x1e, 0x39, 0x70, 0x1c, 0xf9, 0xb4, 0x6b,
        0xd2, 0x5b, 0xf5, 0xf0, 0x59, 0x5b, 0xbe, 0x24,
        0x65, 0x51, 0x41, 0x43, 0x8e, 0x7a, 0x10, 0x0b
    };

    /* RFC 8032 §7.1 TEST 2 (1-byte message 0x72) */
    static const uint8_t pub2[32] = {
        0x3d, 0x40, 0x17, 0xc3, 0xe8, 0x43, 0x89, 0x5a,
        0x92, 0xb7, 0x0a, 0xa7, 0x4d, 0x1b, 0x7e, 0xbc,
        0x9c, 0x98, 0x2c, 0xcf, 0x2e, 0xc4, 0x96, 0x8c,
        0xc0, 0xcd, 0x55, 0xf1, 0x2a, 0xf4, 0x66, 0x0c
    };
    static const uint8_t msg2[1] = { 0x72 };
    static const uint8_t sig2[64] = {
        0x92, 0xa0, 0x09, 0xa9, 0xf0, 0xd4, 0xca, 0xb8,
        0x72, 0x0e, 0x82, 0x0b, 0x5f, 0x64, 0x25, 0x40,
        0xa2, 0xb2, 0x7b, 0x54, 0x16, 0x50, 0x3f, 0x8f,
        0xb3, 0x76, 0x22, 0x23, 0xeb, 0xdb, 0x69, 0xda,
        0x08, 0x5a, 0xc1, 0xe4, 0x3e, 0x15, 0x99, 0x6e,
        0x45, 0x8f, 0x36, 0x13, 0xd0, 0xf1, 0x1d, 0x8c,
        0x38, 0x7b, 0x2e, 0xae, 0xb4, 0x30, 0x2a, 0xee,
        0xb0, 0x0d, 0x29, 0x16, 0x12, 0xbb, 0x0c, 0x00
    };

    /* RFC 8032 §7.1 TEST 3 (2-byte message 0xaf 0x82) */
    static const uint8_t pub3[32] = {
        0xfc, 0x51, 0xcd, 0x8e, 0x62, 0x18, 0xa1, 0xa3,
        0x8d, 0xa4, 0x7e, 0xd0, 0x02, 0x30, 0xf0, 0x58,
        0x08, 0x16, 0xed, 0x13, 0xba, 0x33, 0x03, 0xac,
        0x5d, 0xeb, 0x91, 0x15, 0x48, 0x90, 0x80, 0x25
    };
    static const uint8_t msg3[2] = { 0xaf, 0x82 };
    static const uint8_t sig3[64] = {
        0x62, 0x91, 0xd6, 0x57, 0xde, 0xec, 0x24, 0x02,
        0x48, 0x27, 0xe6, 0x9c, 0x3a, 0xbe, 0x01, 0xa3,
        0x0c, 0xe5, 0x48, 0xa2, 0x84, 0x74, 0x3a, 0x44,
        0x5e, 0x36, 0x80, 0xd7, 0xdb, 0x5a, 0xc3, 0xac,
        0x18, 0xff, 0x9b, 0x53, 0x8d, 0x16, 0xf2, 0x90,
        0xae, 0x67, 0xf7, 0x60, 0x98, 0x4d, 0xc6, 0x59,
        0x4a, 0x7c, 0x15, 0xe9, 0x71, 0x6e, 0xd2, 0x8d,
        0xc0, 0x27, 0xbe, 0xce, 0xea, 0x1e, 0xc4, 0x0a
    };

    int64_t m1 = (int64_t)(uintptr_t)make_bytes(NULL, 0);
    int64_t p1 = (int64_t)(uintptr_t)make_bytes(pub1, 32);
    int64_t s1 = (int64_t)(uintptr_t)make_bytes(sig1, 64);
    check(rt_ed25519_verify_checked(m1, p1, s1) == 1, "ed25519 rfc8032 test1 valid");

    uint8_t bad_sig[64];
    memcpy(bad_sig, sig1, 64);
    bad_sig[0] ^= 0x01u;
    check(rt_ed25519_verify_checked(m1, p1, (int64_t)(uintptr_t)make_bytes(bad_sig, 64)) == 0,
          "ed25519 rfc8032 test1 forged sig");

    /* Non-canonical S == L must return 0 */
    static const uint8_t noncanon_s[64] = {
        0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72,
        0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82, 0x8a,
        0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74,
        0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49, 0x01, 0x55,
        0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58,
        0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10
    };
    check(rt_ed25519_verify_checked(m1, p1, (int64_t)(uintptr_t)make_bytes(noncanon_s, 64)) == 0,
          "ed25519 non-canonical S==L rejected");

    /* Identity pubkey (0x01, 0x00...) rejected */
    uint8_t id_pk[32] = { 0x01u };
    check(rt_ed25519_verify_checked(m1, (int64_t)(uintptr_t)make_bytes(id_pk, 32), s1) == 0,
          "ed25519 identity pubkey rejected");

    /* Malformed lengths return -1 */
    check(rt_ed25519_verify_checked(m1, (int64_t)(uintptr_t)make_bytes(pub1, 0), s1) == -1,
          "ed25519 empty pubkey -> -1");
    check(rt_ed25519_verify_checked(m1, p1, (int64_t)(uintptr_t)make_bytes(sig1, 63)) == -1,
          "ed25519 short sig -> -1");
    check(rt_ed25519_verify_checked(3, p1, s1) == -1,
          "ed25519 nil msg -> -1");

    check(rt_ed25519_verify_checked(
              (int64_t)(uintptr_t)make_bytes(msg2, 1),
              (int64_t)(uintptr_t)make_bytes(pub2, 32),
              (int64_t)(uintptr_t)make_bytes(sig2, 64)) == 1,
          "ed25519 rfc8032 test2 valid");
    check(rt_ed25519_verify_checked(
              (int64_t)(uintptr_t)make_bytes(msg3, 2),
              (int64_t)(uintptr_t)make_bytes(pub3, 32),
              (int64_t)(uintptr_t)make_bytes(sig3, 64)) == 1,
          "ed25519 rfc8032 test3 valid");
}

static void test_aes256_gcm_and_ssh_v2(void) {
    /* NIST SP 800-38D Test Case 14 (256-bit key, 96-bit IV, 128-bit PT, no AAD) */
    static const uint8_t key14[32] = {0};
    static const uint8_t iv14[12] = {0};
    static const uint8_t pt14[16] = {0};
    static const uint8_t expected_ct_tag14[32] = {
        0xce,0xa7,0x40,0x3d,0x4d,0x60,0x6b,0x6e,0x07,0x4e,0xc5,0xd3,0xba,0xf3,0x9d,0x18,
        0xd0,0xd1,0xc8,0xa7,0x99,0x99,0x6b,0xf0,0x26,0x5b,0x98,0xb5,0xd4,0x8a,0xb9,0x19
    };

    int64_t k = (int64_t)(uintptr_t)make_bytes(key14, 32);
    int64_t iv = (int64_t)(uintptr_t)make_bytes(iv14, 12);
    int64_t pt = (int64_t)(uintptr_t)make_bytes(pt14, 16);
    int64_t aad0 = (int64_t)(uintptr_t)make_bytes(NULL, 0);

    int64_t enc = rt_tls13_aes256_gcm_encrypt(k, iv, pt, aad0);
    check(bytes_eq(enc, expected_ct_tag14, 32), "aes256-gcm nist tc14 encrypt");

    int64_t ct_only = (int64_t)(uintptr_t)make_bytes(expected_ct_tag14, 16);
    int64_t tag_only = (int64_t)(uintptr_t)make_bytes(expected_ct_tag14 + 16, 16);
    int64_t dec = rt_tls13_aes256_gcm_decrypt(k, iv, ct_only, aad0, tag_only);
    uint8_t expected_dec[17] = { 0x01 };
    memcpy(expected_dec + 1, pt14, 16);
    check(bytes_eq(dec, expected_dec, 17), "aes256-gcm nist tc14 decrypt");

    uint8_t bad_tag[16];
    memcpy(bad_tag, expected_ct_tag14 + 16, 16);
    bad_tag[15] ^= 1u;
    int64_t dec_bad = rt_tls13_aes256_gcm_decrypt(
        k, iv, ct_only, aad0, (int64_t)(uintptr_t)make_bytes(bad_tag, 16)
    );
    uint8_t tag_err = 0x00u;
    check(bytes_eq(dec_bad, &tag_err, 1), "aes256-gcm bad tag -> [0x00]");

    /* SSH AES-256-GCM v2 roundtrip: 4-byte length + padded body + 16-byte tag */
    uint8_t ssh_key[32], ssh_iv[12];
    for (int i = 0; i < 32; i++) ssh_key[i] = 7u;
    for (int i = 0; i < 12; i++) ssh_iv[i] = 9u;
    /* payload = [0x11, 0x22, 0x33], padding_len = 8 -> body_len = 1 + 3 + 8 = 12 */
    uint8_t ssh_body[12] = { 8u, 0x11u, 0x22u, 0x33u, 0,0,0,0,0,0,0,0 };
    uint8_t ssh_aad[4] = { 0u, 0u, 0u, 12u };
    int64_t sk = (int64_t)(uintptr_t)make_bytes(ssh_key, 32);
    int64_t siv = (int64_t)(uintptr_t)make_bytes(ssh_iv, 12);
    int64_t sb = (int64_t)(uintptr_t)make_bytes(ssh_body, 12);
    int64_t sa = (int64_t)(uintptr_t)make_bytes(ssh_aad, 4);

    /* seq = 0 uses iv unchanged */
    int64_t ssh_enc = rt_tls13_aes256_gcm_encrypt(sk, siv, sb, sa);
    SplArray* ssh_enc_arr = (SplArray*)(uintptr_t)ssh_enc;
    check(rt_array_len(ssh_enc_arr) == 28, "ssh packet encrypt len");

    uint8_t pkt[32];
    memcpy(pkt, ssh_aad, 4);
    for (int i = 0; i < 28; i++) pkt[4 + i] = (uint8_t)rt_bytes_u8_at(ssh_enc_arr, i);

    int64_t v2_ok = rt_ssh_aes256_gcm_decrypt_packet_v2(sk, siv, 0, (int64_t)(uintptr_t)make_bytes(pkt, 32));
    static const uint8_t expected_v2_ok[4] = { 0x11u, 0x22u, 0x33u, 0x02u };
    check(bytes_eq(v2_ok, expected_v2_ok, 4), "ssh v2 decrypt ok");

    uint8_t bad_seq_res = 0x01u;
    int64_t v2_bad_seq = rt_ssh_aes256_gcm_decrypt_packet_v2(sk, siv, 1, (int64_t)(uintptr_t)make_bytes(pkt, 32));
    check(bytes_eq(v2_bad_seq, &bad_seq_res, 1), "ssh v2 bad seq -> [0x01]");

    pkt[31] ^= 0x01u;
    int64_t v2_tamper = rt_ssh_aes256_gcm_decrypt_packet_v2(sk, siv, 0, (int64_t)(uintptr_t)make_bytes(pkt, 32));
    check(bytes_eq(v2_tamper, &bad_seq_res, 1), "ssh v2 tampered tag -> [0x01]");

    uint8_t invalid_res = 0x00u;
    int64_t v2_short = rt_ssh_aes256_gcm_decrypt_packet_v2(sk, siv, 0, (int64_t)(uintptr_t)make_bytes(pkt, 10));
    check(bytes_eq(v2_short, &invalid_res, 1), "ssh v2 short packet -> [0x00]");
}

int main(void) {
    test_ed25519_rfc8032();
    test_aes256_gcm_and_ssh_v2();
    if (failures == 0) {
        printf("SFFI_CRYPTO_V2_C_RUNTIME_TEST PASSED (0 failures)\n");
        return 0;
    }
    fprintf(stderr, "SFFI_CRYPTO_V2_C_RUNTIME_TEST FAILED (%d failures)\n", failures);
    return 1;
}
