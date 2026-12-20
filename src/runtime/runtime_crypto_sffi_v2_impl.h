/*
 * Native C runtime providers for SFFI crypto v2 externs:
 *   - rt_tls13_aes256_gcm_encrypt
 *   - rt_tls13_aes256_gcm_decrypt
 *   - rt_ssh_aes256_gcm_decrypt_packet_v2
 *   - rt_ed25519_verify_checked
 *
 * Included directly from runtime_native.c so every core-C and native-build
 * lane gets identical tagged [u8] / i64 ABI semantics without adding a new .c
 * translation unit or changing runtime source rosters.
 *
 * All internal helpers are static with `spl_` prefix (never `rt_`).
 */
#ifndef SPL_RUNTIME_CRYPTO_SFFI_V2_IMPL_H
#define SPL_RUNTIME_CRYPTO_SFFI_V2_IMPL_H

/* -------------------------------------------------------------------------
 * Tagged [u8] / byte-string helpers (matches Rust aes.rs / signature.rs)
 * ------------------------------------------------------------------------- */

static int spl_crypto_read_bytes(int64_t value, uint8_t** out_buf, size_t* out_len) {
    *out_buf = NULL;
    *out_len = 0;
    if (value == 0 || value == rt_core_nil()) return -1;

    int64_t len = rt_core_array_bytes_validate(value);
    if (len >= 0) {
        size_t n = (size_t)len;
        uint8_t* buf = (uint8_t*)malloc(n ? n : 1u);
        if (!buf) return -1;
        if (n > 0 && rt_core_array_bytes_copy_checked(value, buf, len) != len) {
            free(buf);
            return -1;
        }
        *out_buf = buf;
        *out_len = n;
        return 0;
    }

    RtCoreString* s = rt_core_as_string_or_data(value);
    if (!s || s->len < 0) return -1;
    size_t n = (size_t)s->len;
    uint8_t* buf = (uint8_t*)malloc(n ? n : 1u);
    if (!buf) return -1;
    if (n > 0) memcpy(buf, s->data, n);
    *out_buf = buf;
    *out_len = n;
    return 0;
}

static int64_t spl_crypto_make_bytes(const uint8_t* data, size_t len) {
    /*
     * Native Simple `[u8]` indexing and `.pop()` emit `rt_array_get(...) >> 3`,
     * which requires standard tagged `RuntimeValue` integer slots (`rt_array_new`
     * + `rt_value_int(b)`), whereas `rt_byte_array_new_len` sets
     * `RT_CORE_ARRAY_FLAG_BYTES` and `rt_array_get` returns raw untagged bytes.
     * `rt_bytes_u8_at`, `rt_core_array_bytes_*`, `rt_array_pop`, and `rt_array_eq`
     * all accept tagged integer `[u8]` arrays uniformly.
     */
    int64_t cap = len > 0 ? (int64_t)len : 0;
    SplArray* arr = rt_array_new(cap);
    if (!arr) return (int64_t)(uintptr_t)rt_array_new(0);
    RtCoreArray* core = rt_core_array_ptr(arr);
    if (!core || (len > 0 && !core->data)) {
        rt_array_free(arr);
        return (int64_t)(uintptr_t)rt_array_new(0);
    }
    if (len > 0 && data) {
        int64_t* items = (int64_t*)core->data;
        for (size_t i = 0; i < len; i++) {
            items[i] = rt_value_int((int64_t)data[i]);
        }
    }
    core->len = (int64_t)len;
    return (int64_t)(uintptr_t)arr;
}

static int64_t spl_crypto_make_single_byte(uint8_t tag) {
    return spl_crypto_make_bytes(&tag, 1u);
}

static void spl_crypto_zeroize(void* ptr, size_t len) {
    volatile uint8_t* p = (volatile uint8_t*)ptr;
    while (len--) {
        *p++ = 0;
    }
}

/* -------------------------------------------------------------------------
 * AES-256 + GCM (FIPS 197 §5.2 + NIST SP 800-38D)
 * ------------------------------------------------------------------------- */

SPL_RODATA_SECTION("spl_crypto_aes256") static const uint8_t spl_aes256_sbox[256] = {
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

SPL_RODATA_SECTION("spl_crypto_aes256") static const uint8_t spl_aes256_rcon[8] = {
    0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40
};

static uint8_t spl_aes_xtime(uint8_t x) {
    return (uint8_t)((x << 1) ^ ((x & 0x80u) ? 0x1bu : 0x00u));
}

static void spl_aes256_expand_key(const uint8_t key[32], uint8_t expanded[240]) {
    memcpy(expanded, key, 32u);
    for (size_t word_index = 8u; word_index < 60u; word_index++) {
        size_t prev = (word_index - 1u) * 4u;
        uint8_t t0 = expanded[prev];
        uint8_t t1 = expanded[prev + 1u];
        uint8_t t2 = expanded[prev + 2u];
        uint8_t t3 = expanded[prev + 3u];
        size_t mod = word_index % 8u;
        if (mod == 0u) {
            uint8_t r0 = spl_aes256_sbox[t1] ^ spl_aes256_rcon[word_index / 8u];
            uint8_t r1 = spl_aes256_sbox[t2];
            uint8_t r2 = spl_aes256_sbox[t3];
            uint8_t r3 = spl_aes256_sbox[t0];
            t0 = r0; t1 = r1; t2 = r2; t3 = r3;
        } else if (mod == 4u) {
            t0 = spl_aes256_sbox[t0];
            t1 = spl_aes256_sbox[t1];
            t2 = spl_aes256_sbox[t2];
            t3 = spl_aes256_sbox[t3];
        }
        size_t back = (word_index - 8u) * 4u;
        size_t dst = word_index * 4u;
        expanded[dst]      = expanded[back]      ^ t0;
        expanded[dst + 1u] = expanded[back + 1u] ^ t1;
        expanded[dst + 2u] = expanded[back + 2u] ^ t2;
        expanded[dst + 3u] = expanded[back + 3u] ^ t3;
    }
}

static void spl_aes256_encrypt_block(const uint8_t expanded[240], const uint8_t in[16], uint8_t out[16]) {
    uint8_t s[16];
    for (int i = 0; i < 16; i++) s[i] = in[i] ^ expanded[i];

    for (int round = 1; round <= 14; round++) {
        for (int i = 0; i < 16; i++) s[i] = spl_aes256_sbox[s[i]];

        uint8_t tmp;
        tmp = s[1]; s[1] = s[5]; s[5] = s[9]; s[9] = s[13]; s[13] = tmp;
        tmp = s[2]; s[2] = s[10]; s[10] = tmp;
        tmp = s[6]; s[6] = s[14]; s[14] = tmp;
        tmp = s[15]; s[15] = s[11]; s[11] = s[7]; s[7] = s[3]; s[3] = tmp;

        if (round < 14) {
            for (int c = 0; c < 4; c++) {
                int off = c * 4;
                uint8_t a0 = s[off], a1 = s[off + 1], a2 = s[off + 2], a3 = s[off + 3];
                uint8_t t = a0 ^ a1 ^ a2 ^ a3;
                s[off]     ^= t ^ spl_aes_xtime(a0 ^ a1);
                s[off + 1] ^= t ^ spl_aes_xtime(a1 ^ a2);
                s[off + 2] ^= t ^ spl_aes_xtime(a2 ^ a3);
                s[off + 3] ^= t ^ spl_aes_xtime(a3 ^ a0);
            }
        }

        const uint8_t* rk = expanded + (size_t)round * 16u;
        for (int i = 0; i < 16; i++) s[i] ^= rk[i];
    }
    memcpy(out, s, 16u);
}

static void spl_gcm_gf128_mul(uint8_t y[16], const uint8_t h[16]) {
    uint8_t z[16];
    uint8_t v[16];
    memset(z, 0, 16u);
    memcpy(v, h, 16u);
    for (int i = 0; i < 128; i++) {
        if (y[i / 8] & (uint8_t)(0x80u >> (i % 8))) {
            for (int j = 0; j < 16; j++) z[j] ^= v[j];
        }
        uint8_t lsb = (uint8_t)(v[15] & 1u);
        for (int j = 15; j > 0; j--) {
            v[j] = (uint8_t)((v[j] >> 1) | (v[j - 1] << 7));
        }
        v[0] = (uint8_t)(v[0] >> 1);
        if (lsb) v[0] ^= 0xe1u;
    }
    memcpy(y, z, 16u);
}

static void spl_gcm_ghash_update(uint8_t y[16], const uint8_t h[16], const uint8_t* data, size_t len) {
    size_t offset = 0;
    while (offset + 16u <= len) {
        for (size_t j = 0; j < 16u; j++) y[j] ^= data[offset + j];
        spl_gcm_gf128_mul(y, h);
        offset += 16u;
    }
    if (offset < len) {
        size_t rem = len - offset;
        for (size_t j = 0; j < rem; j++) y[j] ^= data[offset + j];
        spl_gcm_gf128_mul(y, h);
    }
}

static void spl_gcm_ghash_finish(
    const uint8_t h[16],
    const uint8_t* aad, size_t aad_len,
    const uint8_t* ct, size_t ct_len,
    uint8_t out[16]
) {
    uint8_t y[16];
    uint8_t len_block[16];
    memset(y, 0, 16u);
    if (aad_len > 0) spl_gcm_ghash_update(y, h, aad, aad_len);
    if (ct_len > 0) spl_gcm_ghash_update(y, h, ct, ct_len);
    uint64_t aad_bits = (uint64_t)aad_len * 8ull;
    uint64_t ct_bits = (uint64_t)ct_len * 8ull;
    for (int i = 0; i < 8; i++) {
        len_block[i] = (uint8_t)(aad_bits >> (56 - i * 8));
        len_block[8 + i] = (uint8_t)(ct_bits >> (56 - i * 8));
    }
    for (int i = 0; i < 16; i++) y[i] ^= len_block[i];
    spl_gcm_gf128_mul(y, h);
    memcpy(out, y, 16u);
}

static void spl_gcm_inc32(uint8_t counter[16]) {
    for (int i = 15; i >= 12; i--) {
        if (++counter[i] != 0) break;
    }
}

static void spl_gcm_gctr(
    const uint8_t expanded[240],
    const uint8_t j0[16],
    const uint8_t* in, size_t len,
    uint8_t* out
) {
    uint8_t counter[16];
    uint8_t stream[16];
    memcpy(counter, j0, 16u);
    size_t offset = 0;
    while (offset < len) {
        spl_gcm_inc32(counter);
        spl_aes256_encrypt_block(expanded, counter, stream);
        size_t chunk = (len - offset < 16u) ? (len - offset) : 16u;
        for (size_t j = 0; j < chunk; j++) {
            out[offset + j] = in[offset + j] ^ stream[j];
        }
        offset += chunk;
    }
    spl_crypto_zeroize(stream, sizeof(stream));
}

int64_t rt_tls13_aes256_gcm_encrypt(
    int64_t key_val, int64_t nonce_val, int64_t plaintext_val, int64_t aad_val
) {
    uint8_t* key = NULL;
    uint8_t* nonce = NULL;
    uint8_t* pt = NULL;
    uint8_t* aad = NULL;
    size_t key_len = 0, nonce_len = 0, pt_len = 0, aad_len = 0;
    int64_t res = spl_crypto_make_bytes(NULL, 0);

    if (spl_crypto_read_bytes(key_val, &key, &key_len) != 0 ||
        spl_crypto_read_bytes(nonce_val, &nonce, &nonce_len) != 0 ||
        spl_crypto_read_bytes(plaintext_val, &pt, &pt_len) != 0 ||
        spl_crypto_read_bytes(aad_val, &aad, &aad_len) != 0) {
        goto cleanup;
    }
    if (key_len != 32u || nonce_len != 12u || pt_len > (size_t)INT64_MAX - 16u) {
        goto cleanup;
    }

    uint8_t expanded[240];
    uint8_t h[16];
    uint8_t zero[16];
    uint8_t j0[16];
    uint8_t ek_j0[16];
    uint8_t ghash_out[16];
    memset(zero, 0, sizeof(zero));
    memset(j0, 0, sizeof(j0));
    memcpy(j0, nonce, 12u);
    j0[15] = 1u;

    spl_aes256_expand_key(key, expanded);
    spl_aes256_encrypt_block(expanded, zero, h);
    spl_aes256_encrypt_block(expanded, j0, ek_j0);

    uint8_t* out = (uint8_t*)malloc(pt_len + 16u);
    if (!out) {
        spl_crypto_zeroize(expanded, sizeof(expanded));
        goto cleanup;
    }
    if (pt_len > 0) {
        spl_gcm_gctr(expanded, j0, pt, pt_len, out);
    }
    spl_gcm_ghash_finish(h, aad, aad_len, out, pt_len, ghash_out);
    for (int i = 0; i < 16; i++) {
        out[pt_len + (size_t)i] = ghash_out[i] ^ ek_j0[i];
    }
    res = spl_crypto_make_bytes(out, pt_len + 16u);
    spl_crypto_zeroize(out, pt_len + 16u);
    free(out);
    spl_crypto_zeroize(expanded, sizeof(expanded));

cleanup:
    if (key) { spl_crypto_zeroize(key, key_len); free(key); }
    if (nonce) free(nonce);
    if (pt) { spl_crypto_zeroize(pt, pt_len); free(pt); }
    if (aad) free(aad);
    return res;
}

static int spl_aes256_gcm_decrypt_raw(
    const uint8_t* key, size_t key_len,
    const uint8_t* nonce, size_t nonce_len,
    const uint8_t* ct, size_t ct_len,
    const uint8_t* aad, size_t aad_len,
    const uint8_t* tag, size_t tag_len,
    uint8_t* pt_out
) {
    if (key_len != 32u || nonce_len != 12u || tag_len != 16u) {
        return -1; /* InvalidInput */
    }
    uint8_t expanded[240];
    uint8_t zero[16];
    uint8_t h[16];
    uint8_t j0[16];
    uint8_t ghash_out[16];
    uint8_t ek_j0[16];
    memset(zero, 0, sizeof(zero));
    memset(j0, 0, sizeof(j0));
    memcpy(j0, nonce, 12u);
    j0[15] = 1u;

    spl_aes256_expand_key(key, expanded);
    spl_aes256_encrypt_block(expanded, zero, h);
    spl_gcm_ghash_finish(h, aad, aad_len, ct, ct_len, ghash_out);
    spl_aes256_encrypt_block(expanded, j0, ek_j0);

    uint8_t diff = 0;
    for (int i = 0; i < 16; i++) {
        diff |= (uint8_t)((ghash_out[i] ^ ek_j0[i]) ^ tag[i]);
    }
    if (diff != 0) {
        spl_crypto_zeroize(expanded, sizeof(expanded));
        return -2; /* TagMismatch */
    }
    if (ct_len > 0) {
        spl_gcm_gctr(expanded, j0, ct, ct_len, pt_out);
    }
    spl_crypto_zeroize(expanded, sizeof(expanded));
    return 0;
}

int64_t rt_tls13_aes256_gcm_decrypt(
    int64_t key_val, int64_t nonce_val, int64_t ciphertext_val, int64_t aad_val, int64_t tag_val
) {
    uint8_t* key = NULL;
    uint8_t* nonce = NULL;
    uint8_t* ct = NULL;
    uint8_t* aad = NULL;
    uint8_t* tag = NULL;
    size_t key_len = 0, nonce_len = 0, ct_len = 0, aad_len = 0, tag_len = 0;
    int64_t res = spl_crypto_make_bytes(NULL, 0);

    if (spl_crypto_read_bytes(key_val, &key, &key_len) != 0 ||
        spl_crypto_read_bytes(nonce_val, &nonce, &nonce_len) != 0 ||
        spl_crypto_read_bytes(ciphertext_val, &ct, &ct_len) != 0 ||
        spl_crypto_read_bytes(aad_val, &aad, &aad_len) != 0 ||
        spl_crypto_read_bytes(tag_val, &tag, &tag_len) != 0) {
        goto cleanup;
    }
    if (key_len != 32u || nonce_len != 12u || tag_len != 16u || ct_len > (size_t)INT64_MAX - 1u) {
        goto cleanup;
    }

    uint8_t* out = (uint8_t*)malloc(1u + ct_len);
    if (!out) goto cleanup;
    int rc = spl_aes256_gcm_decrypt_raw(
        key, key_len, nonce, nonce_len, ct, ct_len, aad, aad_len, tag, tag_len, out + 1
    );
    if (rc == 0) {
        out[0] = 0x01u;
        res = spl_crypto_make_bytes(out, 1u + ct_len);
    } else if (rc == -2) {
        res = spl_crypto_make_single_byte(0x00u);
    }
    spl_crypto_zeroize(out, 1u + ct_len);
    free(out);

cleanup:
    if (key) { spl_crypto_zeroize(key, key_len); free(key); }
    if (nonce) free(nonce);
    if (ct) free(ct);
    if (aad) free(aad);
    if (tag) free(tag);
    return res;
}

int64_t rt_ssh_aes256_gcm_decrypt_packet_v2(
    int64_t key_val, int64_t iv_val, int64_t seq, int64_t packet_val
) {
    uint8_t* key = NULL;
    uint8_t* iv = NULL;
    uint8_t* packet = NULL;
    size_t key_len = 0, iv_len = 0, packet_len = 0;
    int64_t res = spl_crypto_make_single_byte(0x00u);

    if (spl_crypto_read_bytes(key_val, &key, &key_len) != 0 ||
        spl_crypto_read_bytes(iv_val, &iv, &iv_len) != 0 ||
        spl_crypto_read_bytes(packet_val, &packet, &packet_len) != 0) {
        goto cleanup;
    }
    if (key_len != 32u || iv_len != 12u || packet_len < 21u) {
        goto cleanup;
    }

    size_t body_len = packet_len - 20u;
    if (body_len == 0u) {
        goto cleanup;
    }

    uint8_t nonce[12];
    memcpy(nonce, iv, 12u);
    uint64_t carry = (uint64_t)seq;
    for (int idx = 11; idx >= 4 && carry != 0ull; idx--) {
        uint64_t sum = (uint64_t)nonce[idx] + (carry & 0xffull);
        nonce[idx] = (uint8_t)(sum & 0xffull);
        carry = (carry >> 8) + (sum >> 8);
    }

    uint8_t* body = (uint8_t*)malloc(body_len + 1u);
    if (!body) goto cleanup;

    int rc = spl_aes256_gcm_decrypt_raw(
        key, key_len, nonce, 12u,
        packet + 4u, body_len,
        packet, 4u,
        packet + 4u + body_len, 16u,
        body
    );
    if (rc == -2) {
        res = spl_crypto_make_single_byte(0x01u);
        free(body);
        goto cleanup;
    }
    if (rc != 0) {
        free(body);
        goto cleanup;
    }

    size_t padding_len = (size_t)body[0];
    if (1u + padding_len > body_len) {
        spl_crypto_zeroize(body, body_len);
        free(body);
        goto cleanup;
    }

    size_t payload_end = body_len - padding_len;
    size_t payload_len = payload_end - 1u;
    if (payload_len > 0u) {
        memmove(body, body + 1u, payload_len);
    }
    body[payload_len] = 0x02u;
    res = spl_crypto_make_bytes(body, payload_len + 1u);
    spl_crypto_zeroize(body, body_len + 1u);
    free(body);

cleanup:
    if (key) { spl_crypto_zeroize(key, key_len); free(key); }
    if (iv) free(iv);
    if (packet) free(packet);
    return res;
}

/* -------------------------------------------------------------------------
 * Strict RFC 8032 Ed25519 Verification (reusing spl_sha512_compress)
 * ------------------------------------------------------------------------- */

typedef int64_t spl_ed_gf[16];

static void spl_ed_gf_set(spl_ed_gf o, const spl_ed_gf a) {
    for (int i = 0; i < 16; i++) o[i] = a[i];
}

static void spl_ed_gf_0(spl_ed_gf o) {
    for (int i = 0; i < 16; i++) o[i] = 0;
}

static void spl_ed_gf_1(spl_ed_gf o) {
    spl_ed_gf_0(o);
    o[0] = 1;
}

static void spl_ed_gf_car25519(spl_ed_gf o) {
    for (int pass = 0; pass < 2; pass++) {
        for (int i = 0; i < 16; i++) {
            int64_t v = o[i];
            int64_t c = (v >= 0) ? (v >> 16) : -((-v + 65535LL) >> 16);
            o[i] = v - c * 65536LL;
            if (i < 15) {
                o[i + 1] += c;
            } else {
                o[0] += c * 38LL;
            }
        }
    }
}

static void spl_ed_gf_add(spl_ed_gf o, const spl_ed_gf a, const spl_ed_gf b) {
    for (int i = 0; i < 16; i++) o[i] = a[i] + b[i];
}

static void spl_ed_gf_sub(spl_ed_gf o, const spl_ed_gf a, const spl_ed_gf b) {
    for (int i = 0; i < 16; i++) o[i] = a[i] - b[i];
}

static void spl_ed_gf_mul(spl_ed_gf o, const spl_ed_gf a, const spl_ed_gf b) {
    int64_t t[31];
    for (int i = 0; i < 31; i++) t[i] = 0;
    for (int i = 0; i < 16; i++) {
        for (int j = 0; j < 16; j++) {
            t[i + j] += a[i] * b[j];
        }
    }
    for (int i = 0; i < 15; i++) {
        t[i] += 38LL * t[i + 16];
    }
    for (int i = 0; i < 16; i++) o[i] = t[i];
    spl_ed_gf_car25519(o);
    spl_ed_gf_car25519(o);
}

static void spl_ed_gf_sq(spl_ed_gf o, const spl_ed_gf a) {
    spl_ed_gf_mul(o, a, a);
}

static void spl_ed_gf_sel(spl_ed_gf p, spl_ed_gf q, int64_t b) {
    int64_t c = ~(b - 1LL);
    for (int i = 0; i < 16; i++) {
        int64_t t = c & (p[i] ^ q[i]);
        p[i] ^= t;
        q[i] ^= t;
    }
}

static void spl_ed_gf_pack(uint8_t o[32], const spl_ed_gf n) {
    spl_ed_gf t, m;
    spl_ed_gf_set(t, n);
    spl_ed_gf_car25519(t);
    spl_ed_gf_car25519(t);
    spl_ed_gf_car25519(t);
    for (int j = 0; j < 2; j++) {
        m[0] = t[0] - 0xffedLL;
        for (int i = 1; i < 15; i++) {
            m[i] = t[i] - 0xffffLL - ((m[i - 1] >> 16) & 1LL);
            m[i - 1] &= 0xffffLL;
        }
        m[15] = t[15] - 0x7fffLL - ((m[14] >> 16) & 1LL);
        int64_t b = (m[15] >> 16) & 1LL;
        m[14] &= 0xffffLL;
        spl_ed_gf_sel(t, m, 1LL - b);
    }
    for (int i = 0; i < 16; i++) {
        o[2 * i] = (uint8_t)(t[i] & 0xffLL);
        o[2 * i + 1] = (uint8_t)((t[i] >> 8) & 0xffLL);
    }
}

static int spl_ed_gf_neq(const spl_ed_gf a, const spl_ed_gf b) {
    uint8_t c[32], d[32];
    spl_ed_gf_pack(c, a);
    spl_ed_gf_pack(d, b);
    uint8_t diff = 0;
    for (int i = 0; i < 32; i++) diff |= c[i] ^ d[i];
    return diff != 0;
}

static uint8_t spl_ed_gf_par(const spl_ed_gf a) {
    uint8_t d[32];
    spl_ed_gf_pack(d, a);
    return (uint8_t)(d[0] & 1u);
}

static void spl_ed_gf_unpack(spl_ed_gf o, const uint8_t n[32]) {
    for (int i = 0; i < 16; i++) {
        o[i] = (int64_t)n[2 * i] + ((int64_t)n[2 * i + 1] << 8);
    }
    o[15] &= 0x7fffLL;
}

static void spl_ed_gf_inv(spl_ed_gf o, const spl_ed_gf i) {
    spl_ed_gf c;
    spl_ed_gf_set(c, i);
    for (int a = 253; a >= 0; a--) {
        spl_ed_gf_sq(c, c);
        if (a != 2 && a != 4) spl_ed_gf_mul(c, c, i);
    }
    spl_ed_gf_set(o, c);
}

static void spl_ed_gf_pow2523(spl_ed_gf o, const spl_ed_gf i) {
    spl_ed_gf c;
    spl_ed_gf_set(c, i);
    for (int a = 250; a >= 0; a--) {
        spl_ed_gf_sq(c, c);
        if (a != 1) spl_ed_gf_mul(c, c, i);
    }
    spl_ed_gf_set(o, c);
}

SPL_RODATA_SECTION("spl_crypto_ed25519") static const spl_ed_gf spl_ed_D = {
    0x78a3,0x1359,0x4dca,0x75eb,0xd8ab,0x4141,0x0a4d,0x0070,
    0xe898,0x7779,0x4079,0x8cc7,0xfe73,0x2b6f,0x6cee,0x5203
};
SPL_RODATA_SECTION("spl_crypto_ed25519") static const spl_ed_gf spl_ed_D2 = {
    0xf159,0x26b2,0x9b94,0xebd6,0xb156,0x8283,0x149a,0x00e0,
    0xd130,0xeef3,0x80f2,0x198e,0xfce7,0x56df,0xd9dc,0x2406
};
SPL_RODATA_SECTION("spl_crypto_ed25519") static const spl_ed_gf spl_ed_I = {
    0xa0b0,0x4a0e,0x1b27,0xc4ee,0xe478,0xad2f,0x1806,0x2f43,
    0xd7a7,0x3dfb,0x0099,0x2b4d,0xdf0b,0x4fc1,0x2480,0x2b83
};
SPL_RODATA_SECTION("spl_crypto_ed25519") static const spl_ed_gf spl_ed_BX = {
    0xd51a,0x8f25,0x2d60,0xc956,0xa7b2,0x9525,0xc760,0x692c,
    0xdc5c,0xfdd6,0xe231,0xc0a4,0x53fe,0xcd6e,0x36d3,0x2169
};
SPL_RODATA_SECTION("spl_crypto_ed25519") static const spl_ed_gf spl_ed_BY = {
    0x6658,0x6666,0x6666,0x6666,0x6666,0x6666,0x6666,0x6666,
    0x6666,0x6666,0x6666,0x6666,0x6666,0x6666,0x6666,0x6666
};
SPL_RODATA_SECTION("spl_crypto_ed25519") static const uint8_t spl_ed_L[32] = {
    0xed,0xd3,0xf5,0x5c,0x1a,0x63,0x12,0x58,0xd6,0x9c,0xf7,0xa2,0xde,0xf9,0xde,0x14,
    0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x10
};

static int spl_ed_y_is_canonical(const uint8_t s[32]) {
    uint8_t top = (uint8_t)(s[31] & 0x7fu);
    if (top < 0x7fu) return 1;
    for (int i = 30; i >= 1; i--) {
        if (s[i] < 0xffu) return 1;
    }
    return s[0] < 0xedu;
}

static int spl_ed_s_is_canonical(const uint8_t s[32]) {
    for (int i = 31; i >= 0; i--) {
        if (s[i] < spl_ed_L[i]) return 1;
        if (s[i] > spl_ed_L[i]) return 0;
    }
    return 0; /* s == L is rejected */
}

static void spl_ed_point_add(spl_ed_gf p[4], spl_ed_gf q[4]) {
    spl_ed_gf a, b, c, d, e, f, g, h, t;
    spl_ed_gf_sub(a, p[1], p[0]);
    spl_ed_gf_sub(t, q[1], q[0]);
    spl_ed_gf_mul(a, a, t);
    spl_ed_gf_add(b, p[0], p[1]);
    spl_ed_gf_add(t, q[0], q[1]);
    spl_ed_gf_mul(b, b, t);
    spl_ed_gf_mul(c, p[3], q[3]);
    spl_ed_gf_mul(c, c, spl_ed_D2);
    spl_ed_gf_mul(d, p[2], q[2]);
    spl_ed_gf_add(d, d, d);
    spl_ed_gf_sub(e, b, a);
    spl_ed_gf_sub(f, d, c);
    spl_ed_gf_add(g, d, c);
    spl_ed_gf_add(h, b, a);
    spl_ed_gf_mul(p[0], e, f);
    spl_ed_gf_mul(p[1], g, h);
    spl_ed_gf_mul(p[2], f, g);
    spl_ed_gf_mul(p[3], e, h);
}

static void spl_ed_point_cswap(spl_ed_gf p[4], spl_ed_gf q[4], uint8_t b) {
    for (int i = 0; i < 4; i++) spl_ed_gf_sel(p[i], q[i], (int64_t)b);
}

static void spl_ed_point_pack(uint8_t r[32], spl_ed_gf p[4]) {
    spl_ed_gf tx, ty, zi;
    spl_ed_gf_inv(zi, p[2]);
    spl_ed_gf_mul(tx, p[0], zi);
    spl_ed_gf_mul(ty, p[1], zi);
    spl_ed_gf_pack(r, ty);
    r[31] ^= (uint8_t)(spl_ed_gf_par(tx) << 7);
}

static void spl_ed_scalarmult(spl_ed_gf p[4], spl_ed_gf q[4], const uint8_t s[32]) {
    spl_ed_gf_0(p[0]);
    spl_ed_gf_1(p[1]);
    spl_ed_gf_1(p[2]);
    spl_ed_gf_0(p[3]);
    for (int i = 255; i >= 0; i--) {
        uint8_t b = (uint8_t)((s[i / 8] >> (i & 7)) & 1u);
        spl_ed_point_cswap(p, q, b);
        spl_ed_point_add(q, p);
        spl_ed_point_add(p, p);
        spl_ed_point_cswap(p, q, b);
    }
}

static void spl_ed_scalarmult_base(spl_ed_gf p[4], const uint8_t s[32]) {
    spl_ed_gf q[4];
    spl_ed_gf_set(q[0], spl_ed_BX);
    spl_ed_gf_set(q[1], spl_ed_BY);
    spl_ed_gf_1(q[2]);
    spl_ed_gf_mul(q[3], spl_ed_BX, spl_ed_BY);
    spl_ed_scalarmult(p, q, s);
}

static int spl_ed_point_unpack_neg(spl_ed_gf r[4], const uint8_t p_bytes[32]) {
    if (!spl_ed_y_is_canonical(p_bytes)) return -1;

    spl_ed_gf t, chk, num, den, den2, den4, den6;
    spl_ed_gf_1(r[2]);
    spl_ed_gf_unpack(r[1], p_bytes);
    spl_ed_gf_sq(num, r[1]);
    spl_ed_gf_mul(den, num, spl_ed_D);
    spl_ed_gf_sub(num, num, r[2]);
    spl_ed_gf_add(den, r[2], den);

    spl_ed_gf_sq(den2, den);
    spl_ed_gf_sq(den4, den2);
    spl_ed_gf_mul(den6, den4, den2);
    spl_ed_gf_mul(t, den6, den);
    spl_ed_gf_mul(t, t, num);
    spl_ed_gf_pow2523(t, t);
    spl_ed_gf_mul(t, t, num);
    spl_ed_gf_mul(t, t, den);
    spl_ed_gf_mul(t, t, den);
    spl_ed_gf_mul(t, t, den);

    spl_ed_gf_sq(chk, t);
    spl_ed_gf_mul(chk, chk, den);
    if (spl_ed_gf_neq(chk, num)) {
        spl_ed_gf_mul(t, t, spl_ed_I);
        spl_ed_gf_sq(chk, t);
        spl_ed_gf_mul(chk, chk, den);
        if (spl_ed_gf_neq(chk, num)) return -1;
    }

    spl_ed_gf zero;
    spl_ed_gf_0(zero);
    uint8_t sign = (uint8_t)(p_bytes[31] >> 7);
    if (!spl_ed_gf_neq(t, zero) && sign == 1u) {
        return -1;
    }
    if (spl_ed_gf_par(t) == sign) {
        spl_ed_gf_sub(t, zero, t);
    }
    spl_ed_gf_set(r[0], t);
    spl_ed_gf_mul(r[3], r[0], r[1]);
    return 0;
}

static void spl_ed_mod_L(uint8_t r[32], int64_t x[64]) {
    for (int i = 63; i >= 32; i--) {
        int64_t carry = 0;
        for (int j = i - 32; j < i - 12; j++) {
            x[j] += carry - 16LL * x[i] * (int64_t)spl_ed_L[j - (i - 32)];
            carry = (x[j] + 128LL) >> 8;
            x[j] -= carry * 256LL;
        }
        x[i - 12] += carry;
        x[i] = 0;
    }
    int64_t carry = 0;
    for (int j = 0; j < 32; j++) {
        x[j] += carry - (x[31] >> 4) * (int64_t)spl_ed_L[j];
        carry = x[j] >> 8;
        x[j] &= 255LL;
    }
    for (int j = 0; j < 32; j++) {
        x[j] -= carry * (int64_t)spl_ed_L[j];
    }
    for (int i = 0; i < 32; i++) {
        x[i + 1] += x[i] >> 8;
        r[i] = (uint8_t)(x[i] & 255LL);
    }
}

static void spl_ed_sha512_3part(
    const uint8_t r_bytes[32],
    const uint8_t pk_bytes[32],
    const uint8_t* msg, size_t msg_len,
    uint8_t out_hash[64]
) {
    SPL_RODATA_SECTION("spl_crypto_ed25519") static const uint64_t iv[8] = {
        0x6a09e667f3bcc908ull, 0xbb67ae8584caa73bull,
        0x3c6ef372fe94f82bull, 0xa54ff53a5f1d36f1ull,
        0x510e527fade682d1ull, 0x9b05688c2b3e6c1full,
        0x1f83d9abfb41bd6bull, 0x5be0cd19137e2179ull
    };
    uint64_t state[8];
    memcpy(state, iv, sizeof(state));
    uint64_t total_len = 64ull + (uint64_t)msg_len;

    uint8_t block[256];
    size_t fill = 0;
    memcpy(block, r_bytes, 32u);
    memcpy(block + 32u, pk_bytes, 32u);
    fill = 64u;

    size_t offset = 0;
    while (offset < msg_len) {
        size_t take = 128u - fill;
        if (take > msg_len - offset) take = msg_len - offset;
        memcpy(block + fill, msg + offset, take);
        fill += take;
        offset += take;
        if (fill == 128u) {
            spl_sha512_compress(state, block);
            fill = 0u;
        }
    }
    memset(block + fill, 0, sizeof(block) - fill);
    block[fill] = 0x80u;
    size_t final_bytes = (fill < 112u) ? 128u : 256u;
    uint64_t bit_len = total_len << 3;
    for (int i = 0; i < 8; i++) {
        block[final_bytes - 1u - (size_t)i] = (uint8_t)(bit_len >> (i * 8));
    }
    block[final_bytes - 9u] = (uint8_t)(total_len >> 61);
    spl_sha512_compress(state, block);
    if (final_bytes == 256u) spl_sha512_compress(state, block + 128u);

    for (size_t i = 0; i < 64u; i++) {
        out_hash[i] = (uint8_t)(state[i / 8u] >> (56u - 8u * (unsigned)(i % 8u)));
    }
}

static int spl_ed25519_verify_raw(
    const uint8_t* msg, size_t msg_len,
    const uint8_t pk[32],
    const uint8_t sig[64]
) {
    if (!spl_ed_s_is_canonical(sig + 32u)) return 0;

    spl_ed_gf p[4], q[4], r_pt[4];
    if (spl_ed_point_unpack_neg(q, pk) != 0) return 0;
    if (spl_ed_point_unpack_neg(r_pt, sig) != 0) return 0;

    /* Reject identity / small-order public keys (order dividing 8). */
    spl_ed_gf q_tmp[4];
    for (int i = 0; i < 4; i++) spl_ed_gf_set(q_tmp[i], q[i]);
    spl_ed_point_add(q_tmp, q_tmp); /* 2A */
    spl_ed_point_add(q_tmp, q_tmp); /* 4A */
    spl_ed_point_add(q_tmp, q_tmp); /* 8A */
    uint8_t q8_enc[32];
    spl_ed_point_pack(q8_enc, q_tmp);
    uint8_t id_diff = q8_enc[0] ^ 1u;
    for (int i = 1; i < 32; i++) id_diff |= q8_enc[i];
    if (id_diff == 0) return 0;

    uint8_t h_raw[64];
    int64_t x[64];
    uint8_t h_mod[32];
    spl_ed_sha512_3part(sig, pk, msg, msg_len, h_raw);
    for (int i = 0; i < 64; i++) x[i] = (int64_t)h_raw[i];
    spl_ed_mod_L(h_mod, x);

    /* q holds -A (from unpack_neg), so (-A)*h + B*S == R iff S*B == R + h*A. */
    spl_ed_scalarmult(p, q, h_mod);
    spl_ed_scalarmult_base(q, sig + 32u);
    spl_ed_point_add(p, q);

    uint8_t t[32];
    spl_ed_point_pack(t, p);
    uint8_t diff = 0;
    for (int i = 0; i < 32; i++) diff |= t[i] ^ sig[i];
    return diff == 0 ? 1 : 0;
}

int64_t rt_ed25519_verify_checked(int64_t message_val, int64_t pubkey_val, int64_t signature_val) {
    uint8_t* msg = NULL;
    uint8_t* pk = NULL;
    uint8_t* sig = NULL;
    size_t msg_len = 0, pk_len = 0, sig_len = 0;
    int64_t res = -1;

    if (spl_crypto_read_bytes(message_val, &msg, &msg_len) != 0 ||
        spl_crypto_read_bytes(pubkey_val, &pk, &pk_len) != 0 ||
        spl_crypto_read_bytes(signature_val, &sig, &sig_len) != 0) {
        goto cleanup;
    }
    if (pk_len != 32u || sig_len != 64u) {
        res = -1;
        goto cleanup;
    }
    res = (int64_t)spl_ed25519_verify_raw(msg, msg_len, pk, sig);

cleanup:
    if (msg) free(msg);
    if (pk) free(pk);
    if (sig) free(sig);
    return res;
}

int64_t rt_ed25519_verify(int64_t message_val, int64_t pubkey_val, int64_t signature_val) {
    return rt_ed25519_verify_checked(message_val, pubkey_val, signature_val) == 1 ? 1 : 0;
}

/* ============================================================================
 * Shared Hash, Constant-Time, Big-Int Montgomery, ASN.1 DER, Ed25519 Sign,
 * ECDSA P-256 (RFC 6979 + Complete RCB Addition), and RSA-PSS / PKCS#1 v1.5
 * ============================================================================ */

#define SPL_BN_MAX_LIMBS 256u

static int spl_crypto_ct_eq(const uint8_t* a, const uint8_t* b, size_t len) {
    uint8_t diff = 0u;
    for (size_t i = 0; i < len; i++) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    return diff == 0u;
}

static int64_t spl_crypto_make_sign_result(int64_t status, const uint8_t* sig, size_t sig_len) {
    SplArray* pair = rt_array_new(2);
    if (!pair) return rt_core_nil();
    int64_t payload = (status == 0 && sig != NULL)
        ? spl_crypto_make_bytes(sig, sig_len)
        : rt_core_nil();
    if (status == 0 && payload == rt_core_nil()) {
        rt_array_free(pair);
        return rt_core_nil();
    }
    if (!rt_array_push(pair, rt_value_int(status)) ||
        !rt_array_push(pair, payload)) {
        rt_array_free(pair);
        return rt_core_nil();
    }
    return (int64_t)(uintptr_t)pair;
}

/* --- Raw SHA-256, SHA-384, SHA-512, HMAC-SHA256 --- */

static void spl_sha256_raw_parts(
    const uint8_t* p1, size_t l1,
    const uint8_t* p2, size_t l2,
    uint8_t out[32]
) {
    uint32_t state[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    uint8_t block[128];
    size_t fill = 0u;
    const uint8_t* parts[2] = { p1, p2 };
    const size_t lens[2] = { l1, l2 };
    uint64_t total_len = (uint64_t)l1 + (uint64_t)l2;

    for (int pi = 0; pi < 2; pi++) {
        size_t off = 0u;
        while (off < lens[pi]) {
            size_t take = 64u - fill;
            if (take > lens[pi] - off) take = lens[pi] - off;
            memcpy(block + fill, parts[pi] + off, take);
            fill += take;
            off += take;
            if (fill == 64u) {
                rt_sha256_compress(state, block);
                fill = 0u;
            }
        }
    }
    memset(block + fill, 0, sizeof(block) - fill);
    block[fill] = 0x80u;
    size_t final_bytes = (fill < 56u) ? 64u : 128u;
    uint64_t bit_len = total_len << 3;
    for (int i = 0; i < 8; i++) {
        block[final_bytes - 1u - (size_t)i] = (uint8_t)(bit_len >> (i * 8));
    }
    rt_sha256_compress(state, block);
    if (final_bytes == 128u) rt_sha256_compress(state, block + 64u);
    for (size_t i = 0; i < 8u; i++) {
        out[i * 4u + 0u] = (uint8_t)(state[i] >> 24);
        out[i * 4u + 1u] = (uint8_t)(state[i] >> 16);
        out[i * 4u + 2u] = (uint8_t)(state[i] >> 8);
        out[i * 4u + 3u] = (uint8_t)state[i];
    }
    spl_crypto_zeroize(state, sizeof(state));
    spl_crypto_zeroize(block, sizeof(block));
}

static void spl_sha2_512_raw_parts(
    int is_sha384,
    const uint8_t* p1, size_t l1,
    const uint8_t* p2, size_t l2,
    uint8_t* out
) {
    static const uint64_t iv512[8] = {
        0x6a09e667f3bcc908ull, 0xbb67ae8584caa73bull,
        0x3c6ef372fe94f82bull, 0xa54ff53a5f1d36f1ull,
        0x510e527fade682d1ull, 0x9b05688c2b3e6c1full,
        0x1f83d9abfb41bd6bull, 0x5be0cd19137e2179ull
    };
    static const uint64_t iv384[8] = {
        0xcbbb9d5dc1059ed8ull, 0x629a292a367cd507ull,
        0x9159015a3070dd17ull, 0x152fecd8f70e5939ull,
        0x67332667ffc00b31ull, 0x8eb44a8768581511ull,
        0xdb0c2e0d64f98fa7ull, 0x47b5481dbefa4fa4ull
    };
    uint64_t state[8];
    memcpy(state, is_sha384 ? iv384 : iv512, sizeof(state));

    uint8_t block[256];
    size_t fill = 0u;
    const uint8_t* parts[2] = { p1, p2 };
    const size_t lens[2] = { l1, l2 };
    uint64_t total_len = (uint64_t)l1 + (uint64_t)l2;

    for (int pi = 0; pi < 2; pi++) {
        size_t off = 0u;
        while (off < lens[pi]) {
            size_t take = 128u - fill;
            if (take > lens[pi] - off) take = lens[pi] - off;
            memcpy(block + fill, parts[pi] + off, take);
            fill += take;
            off += take;
            if (fill == 128u) {
                spl_sha512_compress(state, block);
                fill = 0u;
            }
        }
    }
    memset(block + fill, 0, sizeof(block) - fill);
    block[fill] = 0x80u;
    size_t final_bytes = (fill < 112u) ? 128u : 256u;
    uint64_t bit_len = total_len << 3;
    for (int i = 0; i < 8; i++) {
        block[final_bytes - 1u - (size_t)i] = (uint8_t)(bit_len >> (i * 8));
    }
    block[final_bytes - 9u] = (uint8_t)(total_len >> 61);
    spl_sha512_compress(state, block);
    if (final_bytes == 256u) spl_sha512_compress(state, block + 128u);

    size_t out_len = is_sha384 ? 48u : 64u;
    for (size_t i = 0; i < out_len; i++) {
        out[i] = (uint8_t)(state[i / 8u] >> (56u - 8u * (unsigned)(i % 8u)));
    }
    spl_crypto_zeroize(state, sizeof(state));
    spl_crypto_zeroize(block, sizeof(block));
}

typedef enum {
    SPL_HASH_SHA256 = 0,
    SPL_HASH_SHA384 = 1,
    SPL_HASH_SHA512 = 2
} SplHashKind;

static size_t spl_hash_len(SplHashKind kind) {
    if (kind == SPL_HASH_SHA256) return 32u;
    if (kind == SPL_HASH_SHA384) return 48u;
    return 64u;
}

static void spl_hash_2parts(
    SplHashKind kind,
    const uint8_t* p1, size_t l1,
    const uint8_t* p2, size_t l2,
    uint8_t* out
) {
    if (kind == SPL_HASH_SHA256) {
        spl_sha256_raw_parts(p1, l1, p2, l2, out);
    } else if (kind == SPL_HASH_SHA384) {
        spl_sha2_512_raw_parts(1, p1, l1, p2, l2, out);
    } else {
        spl_sha2_512_raw_parts(0, p1, l1, p2, l2, out);
    }
}

static void spl_hmac_sha256_seq(
    const uint8_t key[32],
    const uint8_t* data, size_t data_len,
    uint8_t out[32]
) {
    uint8_t ipad[64];
    uint8_t opad[64];
    uint8_t inner[32];
    for (size_t i = 0; i < 64u; i++) {
        uint8_t kb = (i < 32u) ? key[i] : 0u;
        ipad[i] = (uint8_t)(kb ^ 0x36u);
        opad[i] = (uint8_t)(kb ^ 0x5cu);
    }
    spl_sha256_raw_parts(ipad, 64u, data, data_len, inner);
    spl_sha256_raw_parts(opad, 64u, inner, 32u, out);
    spl_crypto_zeroize(ipad, sizeof(ipad));
    spl_crypto_zeroize(opad, sizeof(opad));
    spl_crypto_zeroize(inner, sizeof(inner));
}

/* --- Multi-precision 32-bit LE limbs & Montgomery CIOS --- */

static void spl_bn_zero(uint32_t* a, size_t k) {
    for (size_t i = 0; i < k; i++) a[i] = 0u;
}

static void spl_bn_copy(uint32_t* dst, const uint32_t* src, size_t k) {
    for (size_t i = 0; i < k; i++) dst[i] = src[i];
}

static int spl_bn_is_zero(const uint32_t* a, size_t k) {
    uint32_t acc = 0u;
    for (size_t i = 0; i < k; i++) acc |= a[i];
    return acc == 0u;
}

static int spl_bn_cmp(const uint32_t* a, const uint32_t* b, size_t k) {
    for (size_t i = k; i > 0u; i--) {
        uint32_t av = a[i - 1u];
        uint32_t bv = b[i - 1u];
        if (av < bv) return -1;
        if (av > bv) return 1;
    }
    return 0;
}

static void spl_bn_cselect(uint32_t* dst, const uint32_t* a, const uint32_t* b, size_t k, uint32_t pick_b) {
    uint32_t mask = 0u - (pick_b & 1u);
    for (size_t i = 0; i < k; i++) {
        dst[i] = (a[i] & ~mask) | (b[i] & mask);
    }
}

static void spl_bn_from_be(uint32_t* limbs, size_t k, const uint8_t* be, size_t be_len) {
    spl_bn_zero(limbs, k);
    for (size_t i = 0; i < be_len; i++) {
        size_t rev = be_len - 1u - i;
        size_t limb_idx = i / 4u;
        if (limb_idx < k) {
            limbs[limb_idx] |= ((uint32_t)be[rev]) << ((i % 4u) * 8u);
        }
    }
}

static void spl_bn_to_be(uint8_t* be, size_t be_len, const uint32_t* limbs, size_t k) {
    for (size_t i = 0; i < be_len; i++) {
        size_t pos = be_len - 1u - i;
        size_t limb_idx = pos / 4u;
        uint32_t v = (limb_idx < k) ? limbs[limb_idx] : 0u;
        be[i] = (uint8_t)(v >> ((pos % 4u) * 8u));
    }
}

static void spl_bn_add_mod(uint32_t* r, const uint32_t* a, const uint32_t* b, const uint32_t* m, size_t k) {
    uint32_t sum[SPL_BN_MAX_LIMBS];
    uint32_t diff[SPL_BN_MAX_LIMBS];
    uint64_t carry = 0u;
    for (size_t i = 0; i < k; i++) {
        uint64_t v = (uint64_t)a[i] + (uint64_t)b[i] + carry;
        sum[i] = (uint32_t)v;
        carry = v >> 32;
    }
    uint64_t borrow = 0u;
    for (size_t i = 0; i < k; i++) {
        uint64_t v = (uint64_t)sum[i] - (uint64_t)m[i] - borrow;
        diff[i] = (uint32_t)v;
        borrow = (v >> 63) & 1u;
    }
    uint32_t use_sub = (uint32_t)((carry != 0u) | (borrow == 0u));
    spl_bn_cselect(r, sum, diff, k, use_sub);
}

static void spl_bn_sub_mod(uint32_t* r, const uint32_t* a, const uint32_t* b, const uint32_t* m, size_t k) {
    uint32_t diff[SPL_BN_MAX_LIMBS];
    uint32_t fixed[SPL_BN_MAX_LIMBS];
    uint64_t borrow = 0u;
    for (size_t i = 0; i < k; i++) {
        uint64_t v = (uint64_t)a[i] - (uint64_t)b[i] - borrow;
        diff[i] = (uint32_t)v;
        borrow = (v >> 63) & 1u;
    }
    uint64_t carry = 0u;
    for (size_t i = 0; i < k; i++) {
        uint64_t v = (uint64_t)diff[i] + (uint64_t)m[i] + carry;
        fixed[i] = (uint32_t)v;
        carry = v >> 32;
    }
    spl_bn_cselect(r, diff, fixed, k, (uint32_t)borrow);
}

static uint32_t spl_bn_mont_inv32(uint32_t m0) {
    uint32_t inv = 1u;
    for (int i = 0; i < 5; i++) {
        inv = inv * (2u - m0 * inv);
    }
    return 0u - inv;
}

static void spl_bn_mont_mul(
    uint32_t* r,
    const uint32_t* a,
    const uint32_t* b,
    const uint32_t* m,
    size_t k,
    uint32_t m0inv
) {
    uint32_t t[SPL_BN_MAX_LIMBS + 2u];
    uint32_t sub[SPL_BN_MAX_LIMBS];
    for (size_t i = 0; i < k + 2u; i++) t[i] = 0u;

    for (size_t i = 0; i < k; i++) {
        uint64_t c = 0u;
        uint64_t ai = (uint64_t)a[i];
        for (size_t j = 0; j < k; j++) {
            uint64_t prod = ai * (uint64_t)b[j] + (uint64_t)t[j] + c;
            t[j] = (uint32_t)prod;
            c = prod >> 32;
        }
        uint64_t sum = (uint64_t)t[k] + c;
        t[k] = (uint32_t)sum;
        t[k + 1u] = (uint32_t)(sum >> 32);

        uint32_t q = t[0] * m0inv;
        c = ((uint64_t)t[0] + (uint64_t)q * (uint64_t)m[0]) >> 32;
        for (size_t j = 1u; j < k; j++) {
            uint64_t prod = (uint64_t)q * (uint64_t)m[j] + (uint64_t)t[j] + c;
            t[j - 1u] = (uint32_t)prod;
            c = prod >> 32;
        }
        sum = (uint64_t)t[k] + c;
        t[k - 1u] = (uint32_t)sum;
        t[k] = t[k + 1u] + (uint32_t)(sum >> 32);
        t[k + 1u] = 0u;
    }

    uint64_t borrow = 0u;
    for (size_t i = 0; i < k; i++) {
        uint64_t v = (uint64_t)t[i] - (uint64_t)m[i] - borrow;
        sub[i] = (uint32_t)v;
        borrow = (v >> 63) & 1u;
    }
    uint32_t need_sub = (uint32_t)((t[k] != 0u) | (borrow == 0u));
    spl_bn_cselect(r, t, sub, k, need_sub);
    spl_crypto_zeroize(t, (k + 2u) * sizeof(uint32_t));
    spl_crypto_zeroize(sub, k * sizeof(uint32_t));
}

static void spl_bn_mont_r2(uint32_t* r2, const uint32_t* m, size_t k) {
    spl_bn_zero(r2, k);
    r2[0] = 1u;
    size_t total_bits = k * 32u * 2u;
    for (size_t bit = 0; bit < total_bits; bit++) {
        spl_bn_add_mod(r2, r2, r2, m, k);
    }
}

static void spl_bn_modexp_be_exp(
    uint32_t* out,
    const uint32_t* base,
    const uint8_t* exp_be,
    size_t exp_len,
    const uint32_t* mod,
    const uint32_t* r2,
    size_t k,
    uint32_t m0inv
) {
    uint32_t one[SPL_BN_MAX_LIMBS];
    uint32_t acc[SPL_BN_MAX_LIMBS];
    uint32_t base_m[SPL_BN_MAX_LIMBS];
    uint32_t prod[SPL_BN_MAX_LIMBS];
    spl_bn_zero(one, k);
    one[0] = 1u;
    spl_bn_mont_mul(acc, one, r2, mod, k, m0inv);
    spl_bn_mont_mul(base_m, base, r2, mod, k, m0inv);

    for (size_t i = 0; i < exp_len; i++) {
        uint8_t byte = exp_be[i];
        for (int b = 7; b >= 0; b--) {
            spl_bn_mont_mul(acc, acc, acc, mod, k, m0inv);
            spl_bn_mont_mul(prod, acc, base_m, mod, k, m0inv);
            uint32_t bit = (uint32_t)((byte >> b) & 1u);
            spl_bn_cselect(acc, acc, prod, k, bit);
        }
    }
    spl_bn_mont_mul(out, acc, one, mod, k, m0inv);
    spl_crypto_zeroize(acc, k * sizeof(uint32_t));
    spl_crypto_zeroize(base_m, k * sizeof(uint32_t));
    spl_crypto_zeroize(prod, k * sizeof(uint32_t));
}

/* --- Strict ASN.1 DER Helpers --- */

static int spl_der_read_tlv(
    const uint8_t* buf, size_t len, size_t* pos,
    uint8_t expected_tag,
    const uint8_t** val_out, size_t* val_len_out
) {
    if (!buf || !pos || *pos >= len) return -1;
    size_t cur = *pos;
    if (buf[cur] != expected_tag) return -1;
    cur++;
    if (cur >= len) return -1;
    uint8_t b0 = buf[cur++];
    size_t vlen = 0u;
    if ((b0 & 0x80u) == 0u) {
        vlen = (size_t)b0;
    } else {
        size_t noct = (size_t)(b0 & 0x7Fu);
        if (noct == 0u || noct > 4u || cur + noct > len) return -1;
        if (buf[cur] == 0u) return -1; /* non-minimal length encoding */
        for (size_t i = 0; i < noct; i++) {
            vlen = (vlen << 8) | (size_t)buf[cur++];
        }
        if (vlen < 0x80u) return -1; /* non-minimal long form */
    }
    if (vlen > len - cur) return -1;
    *val_out = buf + cur;
    *val_len_out = vlen;
    *pos = cur + vlen;
    return 0;
}

static int spl_der_read_uint_bytes(
    const uint8_t* buf, size_t len, size_t* pos,
    const uint8_t** mag_out, size_t* mag_len_out
) {
    const uint8_t* v = NULL;
    size_t vlen = 0u;
    if (spl_der_read_tlv(buf, len, pos, 0x02u, &v, &vlen) != 0) return -1;
    if (vlen == 0u) return -1;
    if ((v[0] & 0x80u) != 0u) return -1; /* negative INTEGER rejected */
    if (vlen > 1u && v[0] == 0x00u && (v[1] & 0x80u) == 0u) return -1; /* non-canonical padding */
    if (vlen > 1u && v[0] == 0x00u) {
        v++;
        vlen--;
    }
    *mag_out = v;
    *mag_len_out = vlen;
    return 0;
}

static int spl_der_match_oid(
    const uint8_t* buf, size_t len, size_t* pos,
    const uint8_t* oid, size_t oid_len
) {
    const uint8_t* v = NULL;
    size_t vlen = 0u;
    if (spl_der_read_tlv(buf, len, pos, 0x06u, &v, &vlen) != 0) return -1;
    if (vlen != oid_len || memcmp(v, oid, oid_len) != 0) return -1;
    return 0;
}

/* --- Ed25519 Sign (RFC 8032 + PKCS#8 DER v1/v2) --- */

static int spl_ed25519_parse_pkcs8_seed(const uint8_t* der, size_t der_len, uint8_t seed_out[32]) {
    static const uint8_t oid_ed25519[3] = { 0x2bu, 0x65u, 0x70u };
    const uint8_t* seq = NULL;
    size_t seq_len = 0u;
    size_t top_pos = 0u;
    if (spl_der_read_tlv(der, der_len, &top_pos, 0x30u, &seq, &seq_len) != 0 || top_pos != der_len) {
        return -1;
    }
    size_t pos = 0u;
    const uint8_t* ver = NULL;
    size_t ver_len = 0u;
    if (spl_der_read_uint_bytes(seq, seq_len, &pos, &ver, &ver_len) != 0 || ver_len != 1u || (ver[0] != 0u && ver[0] != 1u)) {
        return -1;
    }
    const uint8_t* alg = NULL;
    size_t alg_len = 0u;
    if (spl_der_read_tlv(seq, seq_len, &pos, 0x30u, &alg, &alg_len) != 0) return -1;
    size_t alg_pos = 0u;
    if (spl_der_match_oid(alg, alg_len, &alg_pos, oid_ed25519, sizeof(oid_ed25519)) != 0 || alg_pos != alg_len) {
        return -1;
    }
    const uint8_t* priv_wrap = NULL;
    size_t priv_wrap_len = 0u;
    if (spl_der_read_tlv(seq, seq_len, &pos, 0x04u, &priv_wrap, &priv_wrap_len) != 0) return -1;
    const uint8_t* seed = NULL;
    size_t seed_len = 0u;
    size_t ppos = 0u;
    if (spl_der_read_tlv(priv_wrap, priv_wrap_len, &ppos, 0x04u, &seed, &seed_len) != 0 ||
        ppos != priv_wrap_len || seed_len != 32u) {
        return -1;
    }
    memcpy(seed_out, seed, 32u);
    return 0;
}

static void spl_ed_ct_reduce_once(uint8_t s[32]) {
    /* Ensure canonical s < L by constant-time conditional subtract of L. */
    uint8_t cand[32];
    int32_t borrow = 0;
    for (int i = 0; i < 32; i++) {
        int32_t v = (int32_t)s[i] - (int32_t)spl_ed_L[i] - borrow;
        if (v < 0) {
            cand[i] = (uint8_t)(v + 256);
            borrow = 1;
        } else {
            cand[i] = (uint8_t)v;
            borrow = 0;
        }
    }
    uint8_t mask = (uint8_t)(0u - (uint8_t)(borrow == 0));
    for (int i = 0; i < 32; i++) {
        s[i] = (uint8_t)((s[i] & ~mask) | (cand[i] & mask));
    }
    spl_crypto_zeroize(cand, sizeof(cand));
}

static void spl_ed25519_sign_raw(const uint8_t seed[32], const uint8_t* msg, size_t msg_len, uint8_t sig_out[64]) {
    uint8_t az[64];
    uint8_t pk[32];
    uint8_t r_hash[64];
    uint8_t r_scalar[32];
    uint8_t k_hash[64];
    uint8_t k_scalar[32];
    int64_t x[64];
    spl_ed_gf pt[4];

    spl_sha2_512_raw_parts(0, seed, 32u, NULL, 0u, az);
    az[0] &= 248u;
    az[31] &= 127u;
    az[31] |= 64u;

    spl_ed_scalarmult_base(pt, az);
    spl_ed_point_pack(pk, pt);

    spl_sha2_512_raw_parts(0, az + 32u, 32u, msg, msg_len, r_hash);
    for (int i = 0; i < 64; i++) x[i] = (int64_t)r_hash[i];
    spl_ed_mod_L(r_scalar, x);
    spl_ed_ct_reduce_once(r_scalar);

    spl_ed_scalarmult_base(pt, r_scalar);
    spl_ed_point_pack(sig_out, pt);

    spl_ed_sha512_3part(sig_out, pk, msg, msg_len, k_hash);
    for (int i = 0; i < 64; i++) x[i] = (int64_t)k_hash[i];
    spl_ed_mod_L(k_scalar, x);
    spl_ed_ct_reduce_once(k_scalar);

    for (int i = 0; i < 64; i++) x[i] = 0;
    for (int i = 0; i < 32; i++) x[i] = (int64_t)r_scalar[i];
    for (int i = 0; i < 32; i++) {
        for (int j = 0; j < 32; j++) {
            x[i + j] += (int64_t)k_scalar[i] * (int64_t)az[j];
        }
    }
    spl_ed_mod_L(sig_out + 32u, x);
    spl_ed_ct_reduce_once(sig_out + 32u);

    spl_crypto_zeroize(az, sizeof(az));
    spl_crypto_zeroize(r_hash, sizeof(r_hash));
    spl_crypto_zeroize(r_scalar, sizeof(r_scalar));
    spl_crypto_zeroize(k_hash, sizeof(k_hash));
    spl_crypto_zeroize(k_scalar, sizeof(k_scalar));
    spl_crypto_zeroize(x, sizeof(x));
}

int64_t rt_ed25519_sign_checked(int64_t pkcs8_val, int64_t message_val) {
    uint8_t* pkcs8 = NULL;
    uint8_t* msg = NULL;
    size_t pkcs8_len = 0u, msg_len = 0u;
    uint8_t seed[32];
    uint8_t sig[64];
    int64_t res = 0;

    if (spl_crypto_read_bytes(pkcs8_val, &pkcs8, &pkcs8_len) != 0 ||
        spl_crypto_read_bytes(message_val, &msg, &msg_len) != 0) {
        res = spl_crypto_make_sign_result(1, NULL, 0u);
        goto cleanup;
    }
    if (spl_ed25519_parse_pkcs8_seed(pkcs8, pkcs8_len, seed) != 0) {
        res = spl_crypto_make_sign_result(2, NULL, 0u);
        goto cleanup;
    }
    spl_ed25519_sign_raw(seed, msg, msg_len, sig);
    res = spl_crypto_make_sign_result(0, sig, sizeof(sig));

cleanup:
    spl_crypto_zeroize(seed, sizeof(seed));
    if (pkcs8) {
        spl_crypto_zeroize(pkcs8, pkcs8_len);
        free(pkcs8);
    }
    if (msg) free(msg);
    return res;
}

int64_t rt_ed25519_sign(int64_t pkcs8_val, int64_t message_val) {
    uint8_t* pkcs8 = NULL;
    uint8_t* msg = NULL;
    size_t pkcs8_len = 0u, msg_len = 0u;
    uint8_t seed[32];
    uint8_t sig[64];
    int64_t res = 0;

    if (spl_crypto_read_bytes(pkcs8_val, &pkcs8, &pkcs8_len) != 0 ||
        spl_crypto_read_bytes(message_val, &msg, &msg_len) != 0 ||
        spl_ed25519_parse_pkcs8_seed(pkcs8, pkcs8_len, seed) != 0) {
        res = spl_crypto_make_bytes(NULL, 0u);
        goto cleanup;
    }
    spl_ed25519_sign_raw(seed, msg, msg_len, sig);
    res = spl_crypto_make_bytes(sig, sizeof(sig));

cleanup:
    spl_crypto_zeroize(seed, sizeof(seed));
    if (pkcs8) {
        spl_crypto_zeroize(pkcs8, pkcs8_len);
        free(pkcs8);
    }
    if (msg) free(msg);
    return res;
}

/* --- ECDSA P-256 (secp256r1): RCB Algorithm 4 + RFC 6979 --- */

static const uint8_t SPL_P256_P_BE[32] = {
    0xff,0xff,0xff,0xff, 0x00,0x00,0x00,0x01, 0x00,0x00,0x00,0x00, 0x00,0x00,0x00,0x00,
    0x00,0x00,0x00,0x00, 0xff,0xff,0xff,0xff, 0xff,0xff,0xff,0xff, 0xff,0xff,0xff,0xff
};
static const uint8_t SPL_P256_PM2_BE[32] = {
    0xff,0xff,0xff,0xff, 0x00,0x00,0x00,0x01, 0x00,0x00,0x00,0x00, 0x00,0x00,0x00,0x00,
    0x00,0x00,0x00,0x00, 0xff,0xff,0xff,0xff, 0xff,0xff,0xff,0xff, 0xff,0xff,0xff,0xfd
};
static const uint8_t SPL_P256_N_BE[32] = {
    0xff,0xff,0xff,0xff, 0x00,0x00,0x00,0x00, 0xff,0xff,0xff,0xff, 0xff,0xff,0xff,0xff,
    0xbc,0xe6,0xfa,0xad, 0xa7,0x17,0x9e,0x84, 0xf3,0xb9,0xca,0xc2, 0xfc,0x63,0x25,0x51
};
static const uint8_t SPL_P256_NM2_BE[32] = {
    0xff,0xff,0xff,0xff, 0x00,0x00,0x00,0x00, 0xff,0xff,0xff,0xff, 0xff,0xff,0xff,0xff,
    0xbc,0xe6,0xfa,0xad, 0xa7,0x17,0x9e,0x84, 0xf3,0xb9,0xca,0xc2, 0xfc,0x63,0x25,0x4f
};
static const uint8_t SPL_P256_B_BE[32] = {
    0x5a,0xc6,0x35,0xd8, 0xaa,0x3a,0x93,0xe7, 0xb3,0xeb,0xbd,0x55, 0x76,0x98,0x86,0xbc,
    0x65,0x1d,0x06,0xb0, 0xcc,0x53,0xb0,0xf6, 0x3b,0xce,0x3c,0x3e, 0x27,0xd2,0x60,0x4b
};
static const uint8_t SPL_P256_GX_BE[32] = {
    0x6b,0x17,0xd1,0xf2, 0xe1,0x2c,0x42,0x47, 0xf8,0xbc,0xe6,0xe5, 0x63,0xa4,0x40,0xf2,
    0x77,0x03,0x7d,0x81, 0x2d,0xeb,0x33,0xa0, 0xf4,0xa1,0x39,0x45, 0xd8,0x98,0xc2,0x96
};
static const uint8_t SPL_P256_GY_BE[32] = {
    0x4f,0xe3,0x42,0xe2, 0xfe,0x1a,0x7f,0x9b, 0x8e,0xe7,0xeb,0x4a, 0x7c,0x0f,0x9e,0x16,
    0x2b,0xce,0x33,0x57, 0x6b,0x31,0x5e,0xce, 0xcb,0xb6,0x40,0x68, 0x37,0xbf,0x51,0xf5
};

typedef struct {
    uint32_t p[8];
    uint32_t p_r2[8];
    uint32_t p0inv;
    uint32_t one_p[8];
    uint32_t b_m[8];
    uint32_t gx_m[8];
    uint32_t gy_m[8];
    uint32_t n[8];
    uint32_t n_r2[8];
    uint32_t n0inv;
} SplP256Ctx;

typedef struct {
    uint32_t x[8];
    uint32_t y[8];
    uint32_t z[8];
} SplP256Point;

static void spl_p256_init_ctx(SplP256Ctx* ctx) {
    uint32_t one[8] = { 1u, 0u, 0u, 0u, 0u, 0u, 0u, 0u };
    uint32_t b[8], gx[8], gy[8];
    spl_bn_from_be(ctx->p, 8u, SPL_P256_P_BE, 32u);
    ctx->p0inv = spl_bn_mont_inv32(ctx->p[0]);
    spl_bn_mont_r2(ctx->p_r2, ctx->p, 8u);
    spl_bn_mont_mul(ctx->one_p, one, ctx->p_r2, ctx->p, 8u, ctx->p0inv);

    spl_bn_from_be(b, 8u, SPL_P256_B_BE, 32u);
    spl_bn_from_be(gx, 8u, SPL_P256_GX_BE, 32u);
    spl_bn_from_be(gy, 8u, SPL_P256_GY_BE, 32u);
    spl_bn_mont_mul(ctx->b_m, b, ctx->p_r2, ctx->p, 8u, ctx->p0inv);
    spl_bn_mont_mul(ctx->gx_m, gx, ctx->p_r2, ctx->p, 8u, ctx->p0inv);
    spl_bn_mont_mul(ctx->gy_m, gy, ctx->p_r2, ctx->p, 8u, ctx->p0inv);

    spl_bn_from_be(ctx->n, 8u, SPL_P256_N_BE, 32u);
    ctx->n0inv = spl_bn_mont_inv32(ctx->n[0]);
    spl_bn_mont_r2(ctx->n_r2, ctx->n, 8u);
}

/* Complete projective point addition (Renes-Costello-Batina 2015 Alg. 4, a = -3) in Mont(mod p). */
static void spl_p256_point_add(
    const SplP256Ctx* ctx,
    SplP256Point* out,
    const SplP256Point* P,
    const SplP256Point* Q
) {
    uint32_t t0[8], t1[8], t2[8], t3[8], t4[8], X3[8], Y3[8], Z3[8];
    const uint32_t* p = ctx->p;
    uint32_t inv = ctx->p0inv;

    spl_bn_mont_mul(t0, P->x, Q->x, p, 8u, inv);
    spl_bn_mont_mul(t1, P->y, Q->y, p, 8u, inv);
    spl_bn_mont_mul(t2, P->z, Q->z, p, 8u, inv);

    spl_bn_add_mod(t3, P->x, P->y, p, 8u);
    spl_bn_add_mod(t4, Q->x, Q->y, p, 8u);
    spl_bn_mont_mul(t3, t3, t4, p, 8u, inv);
    spl_bn_add_mod(t4, t0, t1, p, 8u);
    spl_bn_sub_mod(t3, t3, t4, p, 8u);

    spl_bn_add_mod(t4, P->y, P->z, p, 8u);
    spl_bn_add_mod(X3, Q->y, Q->z, p, 8u);
    spl_bn_mont_mul(t4, t4, X3, p, 8u, inv);
    spl_bn_add_mod(X3, t1, t2, p, 8u);
    spl_bn_sub_mod(t4, t4, X3, p, 8u);

    spl_bn_add_mod(X3, P->x, P->z, p, 8u);
    spl_bn_add_mod(Y3, Q->x, Q->z, p, 8u);
    spl_bn_mont_mul(X3, X3, Y3, p, 8u, inv);
    spl_bn_add_mod(Y3, t0, t2, p, 8u);
    spl_bn_sub_mod(Y3, X3, Y3, p, 8u);

    spl_bn_mont_mul(Z3, ctx->b_m, t2, p, 8u, inv);
    spl_bn_sub_mod(X3, Y3, Z3, p, 8u);
    spl_bn_add_mod(Z3, X3, X3, p, 8u);
    spl_bn_add_mod(X3, X3, Z3, p, 8u);
    spl_bn_sub_mod(Z3, t1, X3, p, 8u);
    spl_bn_add_mod(X3, t1, X3, p, 8u);

    spl_bn_mont_mul(Y3, ctx->b_m, Y3, p, 8u, inv);
    spl_bn_add_mod(t1, t2, t2, p, 8u);
    spl_bn_add_mod(t2, t1, t2, p, 8u);
    spl_bn_sub_mod(Y3, Y3, t2, p, 8u);
    spl_bn_sub_mod(Y3, Y3, t0, p, 8u);
    spl_bn_add_mod(t1, Y3, Y3, p, 8u);
    spl_bn_add_mod(Y3, t1, Y3, p, 8u);

    spl_bn_add_mod(t1, t0, t0, p, 8u);
    spl_bn_add_mod(t0, t1, t0, p, 8u);
    spl_bn_sub_mod(t0, t0, t2, p, 8u);

    spl_bn_mont_mul(t1, t4, Y3, p, 8u, inv);
    spl_bn_mont_mul(t2, t0, Y3, p, 8u, inv);
    spl_bn_mont_mul(Y3, X3, Z3, p, 8u, inv);
    spl_bn_add_mod(out->y, Y3, t2, p, 8u);

    spl_bn_mont_mul(X3, t3, X3, p, 8u, inv);
    spl_bn_sub_mod(out->x, X3, t1, p, 8u);

    spl_bn_mont_mul(Z3, t4, Z3, p, 8u, inv);
    spl_bn_mont_mul(t1, t3, t0, p, 8u, inv);
    spl_bn_add_mod(out->z, Z3, t1, p, 8u);
}

static void spl_p256_scalarmult(
    const SplP256Ctx* ctx,
    SplP256Point* out,
    const SplP256Point* base,
    const uint32_t scalar[8]
) {
    SplP256Point acc;
    SplP256Point tmp;
    spl_bn_zero(acc.x, 8u);
    spl_bn_copy(acc.y, ctx->one_p, 8u);
    spl_bn_zero(acc.z, 8u);

    for (int i = 7; i >= 0; i--) {
        uint32_t w = scalar[i];
        for (int b = 31; b >= 0; b--) {
            spl_p256_point_add(ctx, &acc, &acc, &acc);
            spl_p256_point_add(ctx, &tmp, &acc, base);
            uint32_t bit = (w >> b) & 1u;
            spl_bn_cselect(acc.x, acc.x, tmp.x, 8u, bit);
            spl_bn_cselect(acc.y, acc.y, tmp.y, 8u, bit);
            spl_bn_cselect(acc.z, acc.z, tmp.z, 8u, bit);
        }
    }
    *out = acc;
    spl_crypto_zeroize(&acc, sizeof(acc));
    spl_crypto_zeroize(&tmp, sizeof(tmp));
}

static int spl_p256_point_from_uncompressed(
    const SplP256Ctx* ctx,
    SplP256Point* pt_out,
    const uint8_t pk[65]
) {
    if (pk[0] != 0x04u) return -1;
    uint32_t x[8], y[8], xm[8], ym[8], lhs[8], rhs[8], three_x[8];
    spl_bn_from_be(x, 8u, pk + 1u, 32u);
    spl_bn_from_be(y, 8u, pk + 33u, 32u);
    if (spl_bn_cmp(x, ctx->p, 8u) >= 0 || spl_bn_cmp(y, ctx->p, 8u) >= 0) return -1;

    spl_bn_mont_mul(xm, x, ctx->p_r2, ctx->p, 8u, ctx->p0inv);
    spl_bn_mont_mul(ym, y, ctx->p_r2, ctx->p, 8u, ctx->p0inv);

    spl_bn_mont_mul(lhs, ym, ym, ctx->p, 8u, ctx->p0inv);
    spl_bn_mont_mul(rhs, xm, xm, ctx->p, 8u, ctx->p0inv);
    spl_bn_mont_mul(rhs, rhs, xm, ctx->p, 8u, ctx->p0inv);
    spl_bn_add_mod(three_x, xm, xm, ctx->p, 8u);
    spl_bn_add_mod(three_x, three_x, xm, ctx->p, 8u);
    spl_bn_sub_mod(rhs, rhs, three_x, ctx->p, 8u);
    spl_bn_add_mod(rhs, rhs, ctx->b_m, ctx->p, 8u);
    if (spl_bn_cmp(lhs, rhs, 8u) != 0) return -1;

    spl_bn_copy(pt_out->x, xm, 8u);
    spl_bn_copy(pt_out->y, ym, 8u);
    spl_bn_copy(pt_out->z, ctx->one_p, 8u);
    return 0;
}

static void spl_p256_mod_n_from_digest(const SplP256Ctx* ctx, uint32_t z[8], const uint8_t digest[32]) {
    spl_bn_from_be(z, 8u, digest, 32u);
    if (spl_bn_cmp(z, ctx->n, 8u) >= 0) {
        spl_bn_sub_mod(z, z, ctx->n, ctx->n, 8u);
    }
}

static int spl_p256_parse_pkcs8_d(const SplP256Ctx* ctx, const uint8_t* der, size_t der_len, uint8_t d_be_out[32]) {
    static const uint8_t oid_ec_pub[7] = { 0x2au, 0x86u, 0x48u, 0xceu, 0x3du, 0x02u, 0x01u };
    static const uint8_t oid_p256[8] = { 0x2au, 0x86u, 0x48u, 0xceu, 0x3du, 0x03u, 0x01u, 0x07u };

    const uint8_t* seq = NULL;
    size_t seq_len = 0u;
    size_t top = 0u;
    if (spl_der_read_tlv(der, der_len, &top, 0x30u, &seq, &seq_len) != 0 || top != der_len) return -1;

    size_t pos = 0u;
    const uint8_t* ver = NULL;
    size_t ver_len = 0u;
    if (spl_der_read_uint_bytes(seq, seq_len, &pos, &ver, &ver_len) != 0 || ver_len != 1u || ver[0] > 1u) {
        return -1;
    }

    const uint8_t* alg = NULL;
    size_t alg_len = 0u;
    if (spl_der_read_tlv(seq, seq_len, &pos, 0x30u, &alg, &alg_len) != 0) return -1;
    size_t apos = 0u;
    if (spl_der_match_oid(alg, alg_len, &apos, oid_ec_pub, sizeof(oid_ec_pub)) != 0 ||
        spl_der_match_oid(alg, alg_len, &apos, oid_p256, sizeof(oid_p256)) != 0 ||
        apos != alg_len) {
        return -1;
    }

    const uint8_t* ec_wrap = NULL;
    size_t ec_wrap_len = 0u;
    if (spl_der_read_tlv(seq, seq_len, &pos, 0x04u, &ec_wrap, &ec_wrap_len) != 0) return -1;

    const uint8_t* ec_seq = NULL;
    size_t ec_seq_len = 0u;
    size_t wpos = 0u;
    if (spl_der_read_tlv(ec_wrap, ec_wrap_len, &wpos, 0x30u, &ec_seq, &ec_seq_len) != 0 || wpos != ec_wrap_len) {
        return -1;
    }
    size_t epos = 0u;
    const uint8_t* ec_ver = NULL;
    size_t ec_ver_len = 0u;
    if (spl_der_read_uint_bytes(ec_seq, ec_seq_len, &epos, &ec_ver, &ec_ver_len) != 0 ||
        ec_ver_len != 1u || ec_ver[0] != 1u) {
        return -1;
    }
    const uint8_t* d_bytes = NULL;
    size_t d_len = 0u;
    if (spl_der_read_tlv(ec_seq, ec_seq_len, &epos, 0x04u, &d_bytes, &d_len) != 0) return -1;
    if (d_len == 0u || d_len > 32u) return -1;

    memset(d_be_out, 0, 32u);
    memcpy(d_be_out + (32u - d_len), d_bytes, d_len);
    uint32_t d[8];
    spl_bn_from_be(d, 8u, d_be_out, 32u);
    int bad_d = spl_bn_is_zero(d, 8u) || (spl_bn_cmp(d, ctx->n, 8u) >= 0);
    spl_crypto_zeroize(d, sizeof(d));
    if (bad_d) return -1;

    /* Validate optional [0] parameters OID if present */
    if (epos < ec_seq_len && ec_seq[epos] == 0xA0u) {
        const uint8_t* opt0 = NULL;
        size_t opt0_len = 0u;
        if (spl_der_read_tlv(ec_seq, ec_seq_len, &epos, 0xA0u, &opt0, &opt0_len) != 0) return -1;
        size_t o0 = 0u;
        if (spl_der_match_oid(opt0, opt0_len, &o0, oid_p256, sizeof(oid_p256)) != 0 || o0 != opt0_len) {
            return -1;
        }
    }
    return 0;
}

static int spl_ecdsa_p256_verify_raw(
    const uint8_t pk[65],
    const uint8_t* msg, size_t msg_len,
    const uint8_t sig[64]
) {
    SplP256Ctx ctx;
    spl_p256_init_ctx(&ctx);

    uint32_t r[8], s[8];
    spl_bn_from_be(r, 8u, sig, 32u);
    spl_bn_from_be(s, 8u, sig + 32u, 32u);
    if (spl_bn_is_zero(r, 8u) || spl_bn_cmp(r, ctx.n, 8u) >= 0) return 0;
    if (spl_bn_is_zero(s, 8u) || spl_bn_cmp(s, ctx.n, 8u) >= 0) return 0;

    SplP256Point Q;
    if (spl_p256_point_from_uncompressed(&ctx, &Q, pk) != 0) return 0;

    uint8_t digest[32];
    spl_sha256_raw_parts(msg, msg_len, NULL, 0u, digest);
    uint32_t z[8];
    spl_p256_mod_n_from_digest(&ctx, z, digest);

    uint32_t w[8], u1[8], u2[8], z_m[8], r_m[8], w_m[8], u1_m[8], u2_m[8];
    uint32_t one[8] = { 1u, 0u, 0u, 0u, 0u, 0u, 0u, 0u };
    spl_bn_modexp_be_exp(w, s, SPL_P256_NM2_BE, 32u, ctx.n, ctx.n_r2, 8u, ctx.n0inv);
    spl_bn_mont_mul(w_m, w, ctx.n_r2, ctx.n, 8u, ctx.n0inv);
    spl_bn_mont_mul(z_m, z, ctx.n_r2, ctx.n, 8u, ctx.n0inv);
    spl_bn_mont_mul(r_m, r, ctx.n_r2, ctx.n, 8u, ctx.n0inv);
    spl_bn_mont_mul(u1_m, z_m, w_m, ctx.n, 8u, ctx.n0inv);
    spl_bn_mont_mul(u2_m, r_m, w_m, ctx.n, 8u, ctx.n0inv);
    spl_bn_mont_mul(u1, u1_m, one, ctx.n, 8u, ctx.n0inv);
    spl_bn_mont_mul(u2, u2_m, one, ctx.n, 8u, ctx.n0inv);

    SplP256Point G, R1, R2, R;
    spl_bn_copy(G.x, ctx.gx_m, 8u);
    spl_bn_copy(G.y, ctx.gy_m, 8u);
    spl_bn_copy(G.z, ctx.one_p, 8u);
    spl_p256_scalarmult(&ctx, &R1, &G, u1);
    spl_p256_scalarmult(&ctx, &R2, &Q, u2);
    spl_p256_point_add(&ctx, &R, &R1, &R2);

    if (spl_bn_is_zero(R.z, 8u)) return 0;

    uint32_t z_norm[8], z_inv[8], z_inv_m[8], rx_m[8], rx[8];
    spl_bn_mont_mul(z_norm, R.z, one, ctx.p, 8u, ctx.p0inv);
    spl_bn_modexp_be_exp(z_inv, z_norm, SPL_P256_PM2_BE, 32u, ctx.p, ctx.p_r2, 8u, ctx.p0inv);
    spl_bn_mont_mul(z_inv_m, z_inv, ctx.p_r2, ctx.p, 8u, ctx.p0inv);
    spl_bn_mont_mul(rx_m, R.x, z_inv_m, ctx.p, 8u, ctx.p0inv);
    spl_bn_mont_mul(rx, rx_m, one, ctx.p, 8u, ctx.p0inv);
    if (spl_bn_cmp(rx, ctx.n, 8u) >= 0) {
        spl_bn_sub_mod(rx, rx, ctx.n, ctx.n, 8u);
    }
    return spl_bn_cmp(rx, r, 8u) == 0 ? 1 : 0;
}

static int spl_ecdsa_p256_sign_raw(
    const SplP256Ctx* ctx,
    const uint8_t d_be[32],
    const uint8_t* msg, size_t msg_len,
    uint8_t sig_out[64]
) {
    uint8_t h1[32];
    uint8_t z_be[32];
    uint32_t z[8], d[8], half_n[8];
    uint8_t K[32], V[32], msg_buf[1u + 32u + 32u + 32u];
    uint32_t one[8] = { 1u, 0u, 0u, 0u, 0u, 0u, 0u, 0u };
    int ok = -1;

    spl_sha256_raw_parts(msg, msg_len, NULL, 0u, h1);
    spl_p256_mod_n_from_digest(ctx, z, h1);
    spl_bn_to_be(z_be, 32u, z, 8u);
    spl_bn_from_be(d, 8u, d_be, 32u);

    /* half_n = n >> 1 for canonical low-S normalization */
    for (int i = 0; i < 8; i++) {
        uint32_t hi = (i < 7) ? (ctx->n[i + 1] << 31) : 0u;
        half_n[i] = (ctx->n[i] >> 1) | hi;
    }

    memset(V, 0x01, sizeof(V));
    memset(K, 0x00, sizeof(K));

    memcpy(msg_buf, V, 32u);
    msg_buf[32] = 0x00u;
    memcpy(msg_buf + 33u, d_be, 32u);
    memcpy(msg_buf + 65u, z_be, 32u);
    spl_hmac_sha256_seq(K, msg_buf, 97u, K);
    spl_hmac_sha256_seq(K, V, 32u, V);

    memcpy(msg_buf, V, 32u);
    msg_buf[32] = 0x01u;
    spl_hmac_sha256_seq(K, msg_buf, 97u, K);
    spl_hmac_sha256_seq(K, V, 32u, V);

    SplP256Point G;
    spl_bn_copy(G.x, ctx->gx_m, 8u);
    spl_bn_copy(G.y, ctx->gy_m, 8u);
    spl_bn_copy(G.z, ctx->one_p, 8u);

    for (int attempt = 0; attempt < 64; attempt++) {
        spl_hmac_sha256_seq(K, V, 32u, V);
        uint32_t k[8];
        spl_bn_from_be(k, 8u, V, 32u);
        if (!spl_bn_is_zero(k, 8u) && spl_bn_cmp(k, ctx->n, 8u) < 0) {
            SplP256Point R;
            spl_p256_scalarmult(ctx, &R, &G, k);
            if (!spl_bn_is_zero(R.z, 8u)) {
                uint32_t z_norm[8], z_inv[8], z_inv_m[8], rx_m[8], r[8];
                spl_bn_mont_mul(z_norm, R.z, one, ctx->p, 8u, ctx->p0inv);
                spl_bn_modexp_be_exp(z_inv, z_norm, SPL_P256_PM2_BE, 32u, ctx->p, ctx->p_r2, 8u, ctx->p0inv);
                spl_bn_mont_mul(z_inv_m, z_inv, ctx->p_r2, ctx->p, 8u, ctx->p0inv);
                spl_bn_mont_mul(rx_m, R.x, z_inv_m, ctx->p, 8u, ctx->p0inv);
                spl_bn_mont_mul(r, rx_m, one, ctx->p, 8u, ctx->p0inv);
                if (spl_bn_cmp(r, ctx->n, 8u) >= 0) {
                    spl_bn_sub_mod(r, r, ctx->n, ctx->n, 8u);
                }
                if (!spl_bn_is_zero(r, 8u)) {
                    uint32_t k_inv[8], k_inv_m[8], r_m[8], d_m[8], z_m[8], rd_m[8], s[8], neg_s[8];
                    spl_bn_modexp_be_exp(k_inv, k, SPL_P256_NM2_BE, 32u, ctx->n, ctx->n_r2, 8u, ctx->n0inv);
                    spl_bn_mont_mul(k_inv_m, k_inv, ctx->n_r2, ctx->n, 8u, ctx->n0inv);
                    spl_bn_mont_mul(r_m, r, ctx->n_r2, ctx->n, 8u, ctx->n0inv);
                    spl_bn_mont_mul(d_m, d, ctx->n_r2, ctx->n, 8u, ctx->n0inv);
                    spl_bn_mont_mul(z_m, z, ctx->n_r2, ctx->n, 8u, ctx->n0inv);
                    spl_bn_mont_mul(rd_m, r_m, d_m, ctx->n, 8u, ctx->n0inv);
                    spl_bn_add_mod(rd_m, z_m, rd_m, ctx->n, 8u);
                    spl_bn_mont_mul(s, k_inv_m, rd_m, ctx->n, 8u, ctx->n0inv);
                    spl_bn_mont_mul(s, s, one, ctx->n, 8u, ctx->n0inv);
                    if (!spl_bn_is_zero(s, 8u)) {
                        spl_bn_sub_mod(neg_s, ctx->n, s, ctx->n, 8u);
                        spl_bn_cselect(s, s, neg_s, 8u, (uint32_t)(spl_bn_cmp(s, half_n, 8u) > 0));
                        spl_bn_to_be(sig_out, 32u, r, 8u);
                        spl_bn_to_be(sig_out + 32u, 32u, s, 8u);
                        ok = 0;
                        spl_crypto_zeroize(k, sizeof(k));
                        spl_crypto_zeroize(k_inv, sizeof(k_inv));
                        spl_crypto_zeroize(k_inv_m, sizeof(k_inv_m));
                        spl_crypto_zeroize(d_m, sizeof(d_m));
                        spl_crypto_zeroize(rd_m, sizeof(rd_m));
                        break;
                    }
                }
            }
        }
        spl_crypto_zeroize(k, sizeof(k));
        memcpy(msg_buf, V, 32u);
        msg_buf[32] = 0x00u;
        spl_hmac_sha256_seq(K, msg_buf, 33u, K);
        spl_hmac_sha256_seq(K, V, 32u, V);
    }

    spl_crypto_zeroize(d, sizeof(d));
    spl_crypto_zeroize(K, sizeof(K));
    spl_crypto_zeroize(V, sizeof(V));
    spl_crypto_zeroize(msg_buf, sizeof(msg_buf));
    return ok;
}

int64_t rt_ecdsa_p256_verify_checked(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    uint8_t* pk = NULL;
    uint8_t* msg = NULL;
    uint8_t* sig = NULL;
    size_t pk_len = 0u, msg_len = 0u, sig_len = 0u;
    int64_t res = -1;

    if (spl_crypto_read_bytes(pubkey_val, &pk, &pk_len) != 0 ||
        spl_crypto_read_bytes(message_val, &msg, &msg_len) != 0 ||
        spl_crypto_read_bytes(signature_val, &sig, &sig_len) != 0) {
        goto cleanup;
    }
    if (sig_len != 64u) {
        res = -1;
        goto cleanup;
    }
    if (pk_len != 65u || pk[0] != 0x04u) {
        res = 0;
        goto cleanup;
    }
    res = (int64_t)spl_ecdsa_p256_verify_raw(pk, msg, msg_len, sig);

cleanup:
    if (pk) free(pk);
    if (msg) free(msg);
    if (sig) free(sig);
    return res;
}

int64_t rt_ecdsa_p256_verify(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return rt_ecdsa_p256_verify_checked(pubkey_val, message_val, signature_val) == 1 ? 1 : 0;
}

int64_t rt_ecdsa_p256_sign_checked(int64_t pkcs8_val, int64_t message_val) {
    uint8_t* pkcs8 = NULL;
    uint8_t* msg = NULL;
    size_t pkcs8_len = 0u, msg_len = 0u;
    uint8_t d_be[32];
    uint8_t sig[64];
    int64_t res = 0;

    if (spl_crypto_read_bytes(pkcs8_val, &pkcs8, &pkcs8_len) != 0 ||
        spl_crypto_read_bytes(message_val, &msg, &msg_len) != 0) {
        res = spl_crypto_make_sign_result(1, NULL, 0u);
        goto cleanup;
    }
    SplP256Ctx ctx;
    spl_p256_init_ctx(&ctx);
    if (spl_p256_parse_pkcs8_d(&ctx, pkcs8, pkcs8_len, d_be) != 0) {
        res = spl_crypto_make_sign_result(2, NULL, 0u);
        goto cleanup;
    }
    if (spl_ecdsa_p256_sign_raw(&ctx, d_be, msg, msg_len, sig) != 0) {
        res = spl_crypto_make_sign_result(3, NULL, 0u);
        goto cleanup;
    }
    res = spl_crypto_make_sign_result(0, sig, sizeof(sig));

cleanup:
    spl_crypto_zeroize(d_be, sizeof(d_be));
    if (pkcs8) {
        spl_crypto_zeroize(pkcs8, pkcs8_len);
        free(pkcs8);
    }
    if (msg) free(msg);
    return res;
}

int64_t rt_ecdsa_p256_sign(int64_t pkcs8_val, int64_t message_val) {
    uint8_t* pkcs8 = NULL;
    uint8_t* msg = NULL;
    size_t pkcs8_len = 0u, msg_len = 0u;
    uint8_t d_be[32];
    uint8_t sig[64];
    int64_t res = 0;

    if (spl_crypto_read_bytes(pkcs8_val, &pkcs8, &pkcs8_len) != 0 ||
        spl_crypto_read_bytes(message_val, &msg, &msg_len) != 0) {
        res = spl_crypto_make_bytes(NULL, 0u);
        goto cleanup;
    }
    SplP256Ctx ctx;
    spl_p256_init_ctx(&ctx);
    if (spl_p256_parse_pkcs8_d(&ctx, pkcs8, pkcs8_len, d_be) != 0 ||
        spl_ecdsa_p256_sign_raw(&ctx, d_be, msg, msg_len, sig) != 0) {
        res = spl_crypto_make_bytes(NULL, 0u);
        goto cleanup;
    }
    res = spl_crypto_make_bytes(sig, sizeof(sig));

cleanup:
    spl_crypto_zeroize(d_be, sizeof(d_be));
    if (pkcs8) {
        spl_crypto_zeroize(pkcs8, pkcs8_len);
        free(pkcs8);
    }
    if (msg) free(msg);
    return res;
}

/* --- RSA SPKI / PKCS#1 Public Key Parser, MGF1, PSS & PKCS#1 v1.5 Verify --- */

typedef struct {
    uint32_t n[SPL_BN_MAX_LIMBS];
    size_t k;
    size_t n_bits;
    size_t mod_len;
    const uint8_t* e_be;
    size_t e_len;
} SplRsaPubKey;

static size_t spl_rsa_bit_length(const uint8_t* be, size_t len) {
    if (len == 0u || be[0] == 0u) return 0u;
    size_t bits = (len - 1u) * 8u;
    uint8_t top = be[0];
    while (top != 0u) {
        bits++;
        top >>= 1;
    }
    return bits;
}

static int spl_rsa_parse_pubkey_der(const uint8_t* der, size_t der_len, SplRsaPubKey* out) {
    static const uint8_t oid_rsa_enc[9] = { 0x2au, 0x86u, 0x48u, 0x86u, 0xf7u, 0x0du, 0x01u, 0x01u, 0x01u };
    static const uint8_t oid_rsa_pss[9] = { 0x2au, 0x86u, 0x48u, 0x86u, 0xf7u, 0x0du, 0x01u, 0x01u, 0x0au };

    const uint8_t* outer = NULL;
    size_t outer_len = 0u;
    size_t top = 0u;
    if (spl_der_read_tlv(der, der_len, &top, 0x30u, &outer, &outer_len) != 0 || top != der_len) return -1;
    if (outer_len == 0u) return -1;

    const uint8_t* pkcs1 = NULL;
    size_t pkcs1_len = 0u;
    if (outer[0] == 0x02u) {
        /* Raw PKCS#1 RSAPublicKey */
        pkcs1 = outer;
        pkcs1_len = outer_len;
    } else if (outer[0] == 0x30u) {
        /* SubjectPublicKeyInfo */
        size_t pos = 0u;
        const uint8_t* alg = NULL;
        size_t alg_len = 0u;
        if (spl_der_read_tlv(outer, outer_len, &pos, 0x30u, &alg, &alg_len) != 0) return -1;
        size_t apos = 0u;
        const uint8_t* oid = NULL;
        size_t oid_len = 0u;
        if (spl_der_read_tlv(alg, alg_len, &apos, 0x06u, &oid, &oid_len) != 0) return -1;
        int is_enc = (oid_len == sizeof(oid_rsa_enc) && memcmp(oid, oid_rsa_enc, oid_len) == 0);
        int is_pss = (oid_len == sizeof(oid_rsa_pss) && memcmp(oid, oid_rsa_pss, oid_len) == 0);
        if (!is_enc && !is_pss) return -1;
        if (is_enc && apos < alg_len) {
            const uint8_t* null_v = NULL;
            size_t null_len = 0u;
            if (spl_der_read_tlv(alg, alg_len, &apos, 0x05u, &null_v, &null_len) != 0 ||
                null_len != 0u || apos != alg_len) {
                return -1;
            }
        }
        const uint8_t* bits = NULL;
        size_t bits_len = 0u;
        if (spl_der_read_tlv(outer, outer_len, &pos, 0x03u, &bits, &bits_len) != 0 || pos != outer_len) {
            return -1;
        }
        if (bits_len < 2u || bits[0] != 0x00u) return -1;
        size_t kpos = 0u;
        if (spl_der_read_tlv(bits + 1u, bits_len - 1u, &kpos, 0x30u, &pkcs1, &pkcs1_len) != 0 ||
            kpos != bits_len - 1u) {
            return -1;
        }
    } else {
        return -1;
    }

    size_t kpos = 0u;
    const uint8_t* n_be = NULL;
    size_t n_len = 0u;
    if (spl_der_read_uint_bytes(pkcs1, pkcs1_len, &kpos, &n_be, &n_len) != 0) return -1;
    if (spl_der_read_uint_bytes(pkcs1, pkcs1_len, &kpos, &out->e_be, &out->e_len) != 0) return -1;
    if (kpos != pkcs1_len) return -1;

    size_t n_bits = spl_rsa_bit_length(n_be, n_len);
    if (n_bits < 2048u || n_bits > 8192u) return -1;
    if ((n_be[n_len - 1u] & 1u) == 0u) return -1; /* modulus must be odd */
    if (out->e_len == 0u || out->e_len > n_len) return -1;
    if ((out->e_be[out->e_len - 1u] & 1u) == 0u) return -1; /* exponent must be odd */
    if (out->e_len == 1u && out->e_be[0] < 3u) return -1; /* e >= 3 */

    out->n_bits = n_bits;
    out->mod_len = (n_bits + 7u) / 8u;
    out->k = (out->mod_len + 3u) / 4u;
    if (out->k > SPL_BN_MAX_LIMBS) return -1;
    spl_bn_from_be(out->n, out->k, n_be, n_len);
    return 0;
}

static void spl_rsa_mgf1(SplHashKind kind, const uint8_t* seed, size_t seed_len, uint8_t* mask, size_t mask_len) {
    size_t hlen = spl_hash_len(kind);
    uint8_t ctr[4];
    uint8_t digest[64];
    size_t off = 0u;
    uint32_t counter = 0u;
    while (off < mask_len) {
        ctr[0] = (uint8_t)(counter >> 24);
        ctr[1] = (uint8_t)(counter >> 16);
        ctr[2] = (uint8_t)(counter >> 8);
        ctr[3] = (uint8_t)counter;
        spl_hash_2parts(kind, seed, seed_len, ctr, 4u, digest);
        size_t take = mask_len - off;
        if (take > hlen) take = hlen;
        memcpy(mask + off, digest, take);
        off += take;
        counter++;
    }
    spl_crypto_zeroize(digest, sizeof(digest));
}

static int spl_rsa_public_em(
    const SplRsaPubKey* pub,
    const uint8_t* sig, size_t sig_len,
    uint8_t* em_out
) {
    if (sig_len != pub->mod_len) return -1;
    uint32_t s[SPL_BN_MAX_LIMBS];
    spl_bn_from_be(s, pub->k, sig, sig_len);
    if (spl_bn_cmp(s, pub->n, pub->k) >= 0) return -1;

    uint32_t m0inv = spl_bn_mont_inv32(pub->n[0]);
    uint32_t r2[SPL_BN_MAX_LIMBS];
    uint32_t m[SPL_BN_MAX_LIMBS];
    spl_bn_mont_r2(r2, pub->n, pub->k);
    spl_bn_modexp_be_exp(m, s, pub->e_be, pub->e_len, pub->n, r2, pub->k, m0inv);
    spl_bn_to_be(em_out, pub->mod_len, m, pub->k);
    return 0;
}

static int spl_rsa_pss_verify_core(
    SplHashKind kind,
    const uint8_t* pub_der, size_t pub_len,
    const uint8_t* msg, size_t msg_len,
    const uint8_t* sig, size_t sig_len
) {
    SplRsaPubKey pub;
    if (spl_rsa_parse_pubkey_der(pub_der, pub_len, &pub) != 0) return -1;

    uint8_t em_buf[1024];
    if (spl_rsa_public_em(&pub, sig, sig_len, em_buf) != 0) return 0;

    size_t em_bits = pub.n_bits - 1u;
    size_t em_len = (em_bits + 7u) / 8u;
    const uint8_t* em = em_buf;
    if (em_len < pub.mod_len) {
        if (em_buf[0] != 0x00u) return 0;
        em = em_buf + 1u;
    }

    size_t hlen = spl_hash_len(kind);
    size_t slen = hlen;
    if (em_len < hlen + slen + 2u) return 0;
    if (em[em_len - 1u] != 0xBCu) return 0;

    size_t db_len = em_len - hlen - 1u;
    const uint8_t* h = em + db_len;
    unsigned top_unused = (unsigned)(8u * em_len - em_bits);
    uint8_t top_mask = (uint8_t)(0xFFu >> top_unused);
    if ((em[0] & (uint8_t)~top_mask) != 0u) return 0;

    uint8_t db[1024];
    spl_rsa_mgf1(kind, h, hlen, db, db_len);
    for (size_t i = 0; i < db_len; i++) {
        db[i] ^= em[i];
    }
    db[0] &= top_mask;

    size_t ps_end = em_len - hlen - slen - 2u;
    for (size_t i = 0; i < ps_end; i++) {
        if (db[i] != 0x00u) return 0;
    }
    if (db[ps_end] != 0x01u) return 0;

    uint8_t m_hash[64];
    spl_hash_2parts(kind, msg, msg_len, NULL, 0u, m_hash);

    uint8_t m_prime[8u + 64u + 64u];
    memset(m_prime, 0, 8u);
    memcpy(m_prime + 8u, m_hash, hlen);
    memcpy(m_prime + 8u + hlen, db + db_len - slen, slen);

    uint8_t h_prime[64];
    spl_hash_2parts(kind, m_prime, 8u + hlen + slen, NULL, 0u, h_prime);
    return spl_crypto_ct_eq(h, h_prime, hlen) ? 1 : 0;
}

static int spl_rsa_pkcs1_verify_core(
    SplHashKind kind,
    const uint8_t* pub_der, size_t pub_len,
    const uint8_t* msg, size_t msg_len,
    const uint8_t* sig, size_t sig_len
) {
    static const uint8_t di_sha256[19] = {
        0x30u,0x31u,0x30u,0x0du,0x06u,0x09u,0x60u,0x86u,0x48u,0x01u,
        0x65u,0x03u,0x04u,0x02u,0x01u,0x05u,0x00u,0x04u,0x20u
    };
    static const uint8_t di_sha512[19] = {
        0x30u,0x51u,0x30u,0x0du,0x06u,0x09u,0x60u,0x86u,0x48u,0x01u,
        0x65u,0x03u,0x04u,0x02u,0x03u,0x05u,0x00u,0x04u,0x40u
    };
    SplRsaPubKey pub;
    if (spl_rsa_parse_pubkey_der(pub_der, pub_len, &pub) != 0) return -1;

    uint8_t em[1024];
    if (spl_rsa_public_em(&pub, sig, sig_len, em) != 0) return 0;

    size_t hlen = spl_hash_len(kind);
    size_t t_len = 19u + hlen;
    if (pub.mod_len < t_len + 11u) return 0;
    if (em[0] != 0x00u || em[1] != 0x01u) return 0;
    size_t ps_end = pub.mod_len - t_len - 1u;
    for (size_t i = 2u; i < ps_end; i++) {
        if (em[i] != 0xFFu) return 0;
    }
    if (em[ps_end] != 0x00u) return 0;

    const uint8_t* di = (kind == SPL_HASH_SHA256) ? di_sha256 : di_sha512;
    uint8_t expected_t[19u + 64u];
    memcpy(expected_t, di, 19u);
    spl_hash_2parts(kind, msg, msg_len, NULL, 0u, expected_t + 19u);
    return spl_crypto_ct_eq(em + ps_end + 1u, expected_t, t_len) ? 1 : 0;
}

static int64_t spl_rsa_verify_bridge(
    SplHashKind kind,
    int is_pss,
    int64_t pubkey_val,
    int64_t message_val,
    int64_t signature_val
) {
    uint8_t* pk = NULL;
    uint8_t* msg = NULL;
    uint8_t* sig = NULL;
    size_t pk_len = 0u, msg_len = 0u, sig_len = 0u;
    int64_t res = -1;

    if (spl_crypto_read_bytes(pubkey_val, &pk, &pk_len) != 0 ||
        spl_crypto_read_bytes(message_val, &msg, &msg_len) != 0 ||
        spl_crypto_read_bytes(signature_val, &sig, &sig_len) != 0) {
        goto cleanup;
    }
    res = is_pss
        ? (int64_t)spl_rsa_pss_verify_core(kind, pk, pk_len, msg, msg_len, sig, sig_len)
        : (int64_t)spl_rsa_pkcs1_verify_core(kind, pk, pk_len, msg, msg_len, sig, sig_len);

cleanup:
    if (pk) free(pk);
    if (msg) free(msg);
    if (sig) free(sig);
    return res;
}

int64_t rt_rsa_pss_sha256_verify_checked(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return spl_rsa_verify_bridge(SPL_HASH_SHA256, 1, pubkey_val, message_val, signature_val);
}

int64_t rt_rsa_pss_sha256_verify(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return rt_rsa_pss_sha256_verify_checked(pubkey_val, message_val, signature_val) == 1 ? 1 : 0;
}

int64_t rt_rsa_pss_sha384_verify_checked(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return spl_rsa_verify_bridge(SPL_HASH_SHA384, 1, pubkey_val, message_val, signature_val);
}

int64_t rt_rsa_pss_sha384_verify(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return rt_rsa_pss_sha384_verify_checked(pubkey_val, message_val, signature_val) == 1 ? 1 : 0;
}

int64_t rt_rsa_pss_sha512_verify_checked(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return spl_rsa_verify_bridge(SPL_HASH_SHA512, 1, pubkey_val, message_val, signature_val);
}

int64_t rt_rsa_pss_sha512_verify(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return rt_rsa_pss_sha512_verify_checked(pubkey_val, message_val, signature_val) == 1 ? 1 : 0;
}

int64_t rt_rsa_sha256_verify_checked(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return spl_rsa_verify_bridge(SPL_HASH_SHA256, 0, pubkey_val, message_val, signature_val);
}

int64_t rt_rsa_sha256_verify(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return rt_rsa_sha256_verify_checked(pubkey_val, message_val, signature_val) == 1 ? 1 : 0;
}

int64_t rt_rsa_sha512_verify_checked(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return spl_rsa_verify_bridge(SPL_HASH_SHA512, 0, pubkey_val, message_val, signature_val);
}

int64_t rt_rsa_sha512_verify(int64_t pubkey_val, int64_t message_val, int64_t signature_val) {
    return rt_rsa_sha512_verify_checked(pubkey_val, message_val, signature_val) == 1 ? 1 : 0;
}

/* -------------------------------------------------------------------------
 * Hosted twins for TLS 1.3 HKDF (RFC 5869 + RFC 8446 §7.1), X25519 (RFC 7748),
 * and 3-arg Ed25519 seed signing (RFC 8032 §5.1.6 with derived-pubkey binding).
 * ------------------------------------------------------------------------- */

static int spl_crypto_read_u8_array(int64_t value, uint8_t** out_buf, size_t* out_len) {
    *out_buf = NULL;
    *out_len = 0u;
    if (value == 0 || value == rt_core_nil()) return -1;
    int64_t len = rt_core_array_bytes_validate(value);
    if (len < 0) return -1;
    size_t n = (size_t)len;
    uint8_t* buf = (uint8_t*)malloc(n ? n : 1u);
    if (!buf) return -1;
    if (n > 0u && rt_core_array_bytes_copy_checked(value, buf, len) != len) {
        free(buf);
        return -1;
    }
    *out_buf = buf;
    *out_len = n;
    return 0;
}

static int64_t spl_crypto_write_u8_array_exact(int64_t out_val, const uint8_t* data, size_t len) {
    if (out_val == 0 || out_val == rt_core_nil()) return 0;
    int64_t actual = rt_core_array_bytes_validate(out_val);
    if (actual < 0 || (size_t)actual != len) return 0;
    if (len == 0u) return 1;
    return rt_array_bytes_store_checked(out_val, data, (int64_t)len) == (int64_t)len ? 1 : 0;
}

static int spl_ed25519_sign_seed_verified(
    const uint8_t seed[32],
    const uint8_t expected_pk[32],
    const uint8_t* msg,
    size_t msg_len,
    uint8_t sig_out[64]
) {
    uint8_t az[64];
    uint8_t pk[32];
    uint8_t r_hash[64];
    uint8_t r_scalar[32];
    uint8_t k_hash[64];
    uint8_t k_scalar[32];
    int64_t x[64];
    spl_ed_gf pt[4];

    spl_sha2_512_raw_parts(0, seed, 32u, NULL, 0u, az);
    az[0] &= 248u;
    az[31] &= 127u;
    az[31] |= 64u;

    spl_ed_scalarmult_base(pt, az);
    spl_ed_point_pack(pk, pt);

    if (!spl_crypto_ct_eq(pk, expected_pk, 32u)) {
        spl_crypto_zeroize(az, sizeof(az));
        spl_crypto_zeroize(pk, sizeof(pk));
        spl_crypto_zeroize(pt, sizeof(pt));
        return -1;
    }

    spl_sha2_512_raw_parts(0, az + 32u, 32u, msg, msg_len, r_hash);
    for (int i = 0; i < 64; i++) x[i] = (int64_t)r_hash[i];
    spl_ed_mod_L(r_scalar, x);
    spl_ed_ct_reduce_once(r_scalar);

    spl_ed_scalarmult_base(pt, r_scalar);
    spl_ed_point_pack(sig_out, pt);

    spl_ed_sha512_3part(sig_out, pk, msg, msg_len, k_hash);
    for (int i = 0; i < 64; i++) x[i] = (int64_t)k_hash[i];
    spl_ed_mod_L(k_scalar, x);
    spl_ed_ct_reduce_once(k_scalar);

    for (int i = 0; i < 64; i++) x[i] = 0;
    for (int i = 0; i < 32; i++) x[i] = (int64_t)r_scalar[i];
    for (int i = 0; i < 32; i++) {
        for (int j = 0; j < 32; j++) {
            x[i + j] += (int64_t)k_scalar[i] * (int64_t)az[j];
        }
    }
    spl_ed_mod_L(sig_out + 32u, x);
    spl_ed_ct_reduce_once(sig_out + 32u);

    spl_crypto_zeroize(az, sizeof(az));
    spl_crypto_zeroize(pk, sizeof(pk));
    spl_crypto_zeroize(r_hash, sizeof(r_hash));
    spl_crypto_zeroize(r_scalar, sizeof(r_scalar));
    spl_crypto_zeroize(k_hash, sizeof(k_hash));
    spl_crypto_zeroize(k_scalar, sizeof(k_scalar));
    spl_crypto_zeroize(x, sizeof(x));
    spl_crypto_zeroize(pt, sizeof(pt));
    return 0;
}

int64_t rt_ed25519_sign_seed(int64_t seed_val, int64_t pubkey_val, int64_t message_val) {
    uint8_t* seed = NULL;
    uint8_t* pubkey = NULL;
    uint8_t* msg = NULL;
    size_t seed_len = 0u, pubkey_len = 0u, msg_len = 0u;
    uint8_t sig[64];
    int64_t res = 0;

    if (spl_crypto_read_u8_array(seed_val, &seed, &seed_len) != 0 ||
        spl_crypto_read_u8_array(pubkey_val, &pubkey, &pubkey_len) != 0 ||
        spl_crypto_read_u8_array(message_val, &msg, &msg_len) != 0 ||
        seed_len != 32u || pubkey_len != 32u) {
        res = spl_crypto_make_bytes(NULL, 0u);
        goto cleanup;
    }
    if (spl_ed25519_sign_seed_verified(seed, pubkey, msg, msg_len, sig) != 0) {
        res = spl_crypto_make_bytes(NULL, 0u);
        goto cleanup;
    }
    res = spl_crypto_make_bytes(sig, sizeof(sig));

cleanup:
    spl_crypto_zeroize(sig, sizeof(sig));
    if (seed) {
        spl_crypto_zeroize(seed, seed_len);
        free(seed);
    }
    if (pubkey) {
        spl_crypto_zeroize(pubkey, pubkey_len);
        free(pubkey);
    }
    if (msg) {
        spl_crypto_zeroize(msg, msg_len);
        free(msg);
    }
    return res;
}

int64_t rt_tls13_ed25519_sign(int64_t seed_val, int64_t pubkey_val, int64_t message_val) {
    return rt_ed25519_sign_seed(seed_val, pubkey_val, message_val);
}

/* --- RFC 7748 X25519 constant-time Montgomery ladder --- */

SPL_RODATA_SECTION("spl_crypto_x25519") static const spl_ed_gf spl_x25519_121665 = {
    0xdb41, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
};

static void spl_x25519_scalarmult(uint8_t out[32], const uint8_t scalar[32], const uint8_t point[32]) {
    uint8_t z[32];
    spl_ed_gf a, b, c, d, e, f, x;
    memcpy(z, scalar, 32u);
    z[0] &= 248u;
    z[31] = (uint8_t)((z[31] & 127u) | 64u);

    spl_ed_gf_unpack(x, point);
    for (int i = 0; i < 16; i++) {
        b[i] = x[i];
        a[i] = 0;
        c[i] = 0;
        d[i] = 0;
    }
    a[0] = 1;
    d[0] = 1;

    for (int i = 254; i >= 0; --i) {
        int64_t r = (int64_t)((z[i >> 3] >> (i & 7)) & 1u);
        spl_ed_gf_sel(a, b, r);
        spl_ed_gf_sel(c, d, r);
        spl_ed_gf_add(e, a, c);
        spl_ed_gf_sub(a, a, c);
        spl_ed_gf_add(c, b, d);
        spl_ed_gf_sub(b, b, d);
        spl_ed_gf_sq(d, e);
        spl_ed_gf_sq(f, a);
        spl_ed_gf_mul(a, c, a);
        spl_ed_gf_mul(c, b, e);
        spl_ed_gf_add(e, a, c);
        spl_ed_gf_sub(a, a, c);
        spl_ed_gf_sq(b, a);
        spl_ed_gf_sub(c, d, f);
        spl_ed_gf_mul(a, c, spl_x25519_121665);
        spl_ed_gf_add(a, a, d);
        spl_ed_gf_mul(c, c, a);
        spl_ed_gf_mul(a, d, f);
        spl_ed_gf_mul(d, b, x);
        spl_ed_gf_sq(b, e);
        spl_ed_gf_sel(a, b, r);
        spl_ed_gf_sel(c, d, r);
    }
    spl_ed_gf_inv(c, c);
    spl_ed_gf_mul(a, a, c);
    spl_ed_gf_pack(out, a);

    spl_crypto_zeroize(z, sizeof(z));
    spl_crypto_zeroize(a, sizeof(a));
    spl_crypto_zeroize(b, sizeof(b));
    spl_crypto_zeroize(c, sizeof(c));
    spl_crypto_zeroize(d, sizeof(d));
    spl_crypto_zeroize(e, sizeof(e));
    spl_crypto_zeroize(f, sizeof(f));
    spl_crypto_zeroize(x, sizeof(x));
}

int64_t rt_tls13_x25519_public_key(int64_t scalar_val) {
    uint8_t* scalar = NULL;
    size_t scalar_len = 0u;
    uint8_t basepoint[32];
    uint8_t out[32];
    int64_t res = 0;

    if (spl_crypto_read_u8_array(scalar_val, &scalar, &scalar_len) != 0 || scalar_len != 32u) {
        res = spl_crypto_make_bytes(NULL, 0u);
        goto cleanup;
    }
    memset(basepoint, 0, sizeof(basepoint));
    basepoint[0] = 9u;
    spl_x25519_scalarmult(out, scalar, basepoint);
    res = spl_crypto_make_bytes(out, sizeof(out));

cleanup:
    spl_crypto_zeroize(out, sizeof(out));
    if (scalar) {
        spl_crypto_zeroize(scalar, scalar_len);
        free(scalar);
    }
    return res;
}

int64_t rt_tls13_x25519_shared_secret(int64_t scalar_val, int64_t point_val) {
    uint8_t* scalar = NULL;
    uint8_t* point = NULL;
    size_t scalar_len = 0u, point_len = 0u;
    uint8_t out[32];
    static const uint8_t zero32[32] = {0};
    int64_t res = 0;

    if (spl_crypto_read_u8_array(scalar_val, &scalar, &scalar_len) != 0 ||
        spl_crypto_read_u8_array(point_val, &point, &point_len) != 0 ||
        scalar_len != 32u || point_len != 32u) {
        res = spl_crypto_make_bytes(NULL, 0u);
        goto cleanup;
    }
    spl_x25519_scalarmult(out, scalar, point);
    /* RFC 7748 §6.1 / RFC 8446 §7.4.2: reject low-order peer points yielding all-zero secret. */
    if (spl_crypto_ct_eq(out, zero32, sizeof(out))) {
        res = spl_crypto_make_bytes(NULL, 0u);
        goto cleanup;
    }
    res = spl_crypto_make_bytes(out, sizeof(out));

cleanup:
    spl_crypto_zeroize(out, sizeof(out));
    if (scalar) {
        spl_crypto_zeroize(scalar, scalar_len);
        free(scalar);
    }
    if (point) {
        spl_crypto_zeroize(point, point_len);
        free(point);
    }
    return res;
}

/* --- RFC 5869 HKDF-SHA256 + RFC 8446 §7.1 TLS 1.3 HkdfLabel --- */

static void spl_hmac_sha256_general(
    const uint8_t* key, size_t key_len,
    const uint8_t* data, size_t data_len,
    uint8_t out[32]
) {
    uint8_t kblock[64];
    uint8_t ipad[64];
    uint8_t opad[64];
    uint8_t inner[32];
    memset(kblock, 0, sizeof(kblock));
    if (key_len > 64u) {
        spl_sha256_raw_parts(key, key_len, NULL, 0u, kblock);
    } else if (key_len > 0u && key != NULL) {
        memcpy(kblock, key, key_len);
    }
    for (size_t i = 0; i < 64u; i++) {
        ipad[i] = (uint8_t)(kblock[i] ^ 0x36u);
        opad[i] = (uint8_t)(kblock[i] ^ 0x5cu);
    }
    spl_sha256_raw_parts(ipad, 64u, data, data_len, inner);
    spl_sha256_raw_parts(opad, 64u, inner, 32u, out);
    spl_crypto_zeroize(kblock, sizeof(kblock));
    spl_crypto_zeroize(ipad, sizeof(ipad));
    spl_crypto_zeroize(opad, sizeof(opad));
    spl_crypto_zeroize(inner, sizeof(inner));
}

static void spl_hkdf_extract_sha256_raw(
    const uint8_t* salt, size_t salt_len,
    const uint8_t* ikm, size_t ikm_len,
    uint8_t prk_out[32]
) {
    static const uint8_t zero_salt[32] = {0};
    if (salt_len == 0u) {
        spl_hmac_sha256_general(zero_salt, 32u, ikm, ikm_len, prk_out);
    } else {
        spl_hmac_sha256_general(salt, salt_len, ikm, ikm_len, prk_out);
    }
}

static int spl_hkdf_expand_sha256_raw(
    const uint8_t* prk, size_t prk_len,
    const uint8_t* info, size_t info_len,
    uint8_t* out, size_t out_len
) {
    if (out_len > 255u * 32u) return -1;
    if (out_len == 0u) return 0;

    size_t msg_cap = 32u + info_len + 1u;
    uint8_t* msg_buf = (uint8_t*)malloc(msg_cap);
    if (!msg_buf) return -1;

    uint8_t t_prev[32];
    size_t t_prev_len = 0u;
    size_t written = 0u;
    uint8_t counter = 1u;

    while (written < out_len) {
        size_t pos = 0u;
        if (t_prev_len > 0u) {
            memcpy(msg_buf, t_prev, t_prev_len);
            pos += t_prev_len;
        }
        if (info_len > 0u && info != NULL) {
            memcpy(msg_buf + pos, info, info_len);
            pos += info_len;
        }
        msg_buf[pos++] = counter;

        spl_hmac_sha256_general(prk, prk_len, msg_buf, pos, t_prev);
        t_prev_len = 32u;

        size_t take = out_len - written;
        if (take > 32u) take = 32u;
        memcpy(out + written, t_prev, take);
        written += take;
        counter = (uint8_t)(counter + 1u);
    }

    spl_crypto_zeroize(t_prev, sizeof(t_prev));
    spl_crypto_zeroize(msg_buf, msg_cap);
    free(msg_buf);
    return 0;
}

static int spl_tls13_hkdf_expand_label_raw(
    const uint8_t* secret, size_t secret_len,
    const uint8_t* label_tail, size_t label_tail_len,
    const uint8_t* context, size_t context_len,
    uint8_t* out, size_t out_len
) {
    if (label_tail_len > 249u || context_len > 255u || out_len > 255u * 32u) {
        return -1;
    }
    uint8_t info[2u + 1u + 255u + 1u + 255u];
    size_t full_label_len = 6u + label_tail_len;
    size_t pos = 0u;
    info[pos++] = (uint8_t)((out_len >> 8) & 0xffu);
    info[pos++] = (uint8_t)(out_len & 0xffu);
    info[pos++] = (uint8_t)full_label_len;
    memcpy(info + pos, "tls13 ", 6u);
    pos += 6u;
    if (label_tail_len > 0u && label_tail != NULL) {
        memcpy(info + pos, label_tail, label_tail_len);
        pos += label_tail_len;
    }
    info[pos++] = (uint8_t)context_len;
    if (context_len > 0u && context != NULL) {
        memcpy(info + pos, context, context_len);
        pos += context_len;
    }
    int rc = spl_hkdf_expand_sha256_raw(secret, secret_len, info, pos, out, out_len);
    spl_crypto_zeroize(info, pos);
    return rc;
}

static int64_t spl_tls13_hkdf_expand_fixed(
    int64_t secret_val,
    const uint8_t* label_tail,
    size_t label_tail_len,
    int has_context,
    int64_t context_val,
    size_t out_len
) {
    uint8_t* secret = NULL;
    uint8_t* context = NULL;
    size_t secret_len = 0u, context_len = 0u;
    uint8_t okm[32];
    int64_t res = rt_core_nil();

    if (out_len > sizeof(okm)) return rt_core_nil();
    if (spl_crypto_read_u8_array(secret_val, &secret, &secret_len) != 0) {
        goto cleanup;
    }
    if (has_context && spl_crypto_read_u8_array(context_val, &context, &context_len) != 0) {
        goto cleanup;
    }
    if (spl_tls13_hkdf_expand_label_raw(
            secret, secret_len, label_tail, label_tail_len,
            context, context_len, okm, out_len) != 0) {
        goto cleanup;
    }
    res = spl_crypto_make_bytes(okm, out_len);

cleanup:
    spl_crypto_zeroize(okm, sizeof(okm));
    if (secret) {
        spl_crypto_zeroize(secret, secret_len);
        free(secret);
    }
    if (context) {
        spl_crypto_zeroize(context, context_len);
        free(context);
    }
    return res;
}

int64_t rt_tls13_hkdf_extract(int64_t salt_val, int64_t ikm_val) {
    uint8_t* salt = NULL;
    uint8_t* ikm = NULL;
    size_t salt_len = 0u, ikm_len = 0u;
    uint8_t prk[32];
    int64_t res = rt_core_nil();

    if (spl_crypto_read_u8_array(salt_val, &salt, &salt_len) != 0 ||
        spl_crypto_read_u8_array(ikm_val, &ikm, &ikm_len) != 0) {
        goto cleanup;
    }
    spl_hkdf_extract_sha256_raw(salt, salt_len, ikm, ikm_len, prk);
    res = spl_crypto_make_bytes(prk, sizeof(prk));

cleanup:
    spl_crypto_zeroize(prk, sizeof(prk));
    if (salt) {
        spl_crypto_zeroize(salt, salt_len);
        free(salt);
    }
    if (ikm) {
        spl_crypto_zeroize(ikm, ikm_len);
        free(ikm);
    }
    return res;
}

int64_t rt_tls13_hkdf_extract_into(int64_t salt_val, int64_t ikm_val, int64_t out_val) {
    uint8_t* salt = NULL;
    uint8_t* ikm = NULL;
    size_t salt_len = 0u, ikm_len = 0u;
    uint8_t prk[32];
    int64_t ok = 0;

    if (spl_crypto_read_u8_array(salt_val, &salt, &salt_len) != 0 ||
        spl_crypto_read_u8_array(ikm_val, &ikm, &ikm_len) != 0) {
        goto cleanup;
    }
    spl_hkdf_extract_sha256_raw(salt, salt_len, ikm, ikm_len, prk);
    ok = spl_crypto_write_u8_array_exact(out_val, prk, sizeof(prk));

cleanup:
    spl_crypto_zeroize(prk, sizeof(prk));
    if (salt) {
        spl_crypto_zeroize(salt, salt_len);
        free(salt);
    }
    if (ikm) {
        spl_crypto_zeroize(ikm, ikm_len);
        free(ikm);
    }
    return ok;
}

int64_t rt_tls13_hkdf_expand_into(int64_t prk_val, int64_t info_val, int64_t out_val, int64_t length) {
    if (length < 0 || length > (int64_t)(255u * 32u)) return 0;
    size_t out_len = (size_t)length;
    uint8_t* prk = NULL;
    uint8_t* info = NULL;
    uint8_t* okm = NULL;
    size_t prk_len = 0u, info_len = 0u;
    int64_t ok = 0;

    if (spl_crypto_read_u8_array(prk_val, &prk, &prk_len) != 0 ||
        spl_crypto_read_u8_array(info_val, &info, &info_len) != 0) {
        goto cleanup;
    }
    okm = (uint8_t*)malloc(out_len ? out_len : 1u);
    if (!okm) goto cleanup;
    if (spl_hkdf_expand_sha256_raw(prk, prk_len, info, info_len, okm, out_len) != 0) {
        goto cleanup;
    }
    ok = spl_crypto_write_u8_array_exact(out_val, okm, out_len);

cleanup:
    if (okm) {
        spl_crypto_zeroize(okm, out_len ? out_len : 1u);
        free(okm);
    }
    if (prk) {
        spl_crypto_zeroize(prk, prk_len);
        free(prk);
    }
    if (info) {
        spl_crypto_zeroize(info, info_len);
        free(info);
    }
    return ok;
}

int64_t rt_tls13_hkdf_expand_label(int64_t secret_val, int64_t label_val, int64_t context_val, int64_t length) {
    if (length < 0 || length > (int64_t)(255u * 32u)) return rt_core_nil();
    size_t out_len = (size_t)length;
    uint8_t* secret = NULL;
    uint8_t* label = NULL;
    uint8_t* context = NULL;
    uint8_t* okm = NULL;
    size_t secret_len = 0u, label_len = 0u, context_len = 0u;
    int64_t res = rt_core_nil();

    if (spl_crypto_read_u8_array(secret_val, &secret, &secret_len) != 0 ||
        spl_crypto_read_u8_array(label_val, &label, &label_len) != 0 ||
        spl_crypto_read_u8_array(context_val, &context, &context_len) != 0) {
        goto cleanup;
    }
    okm = (uint8_t*)malloc(out_len ? out_len : 1u);
    if (!okm) goto cleanup;
    if (spl_tls13_hkdf_expand_label_raw(
            secret, secret_len, label, label_len, context, context_len, okm, out_len) != 0) {
        goto cleanup;
    }
    res = spl_crypto_make_bytes(okm, out_len);

cleanup:
    if (okm) {
        spl_crypto_zeroize(okm, out_len ? out_len : 1u);
        free(okm);
    }
    if (secret) {
        spl_crypto_zeroize(secret, secret_len);
        free(secret);
    }
    if (label) free(label);
    if (context) {
        spl_crypto_zeroize(context, context_len);
        free(context);
    }
    return res;
}

int64_t rt_tls13_hkdf_expand_label_into(
    int64_t secret_val,
    int64_t label_val,
    int64_t context_val,
    int64_t out_val,
    int64_t length
) {
    if (length < 0 || length > (int64_t)(255u * 32u)) return 0;
    size_t out_len = (size_t)length;
    uint8_t* secret = NULL;
    uint8_t* label = NULL;
    uint8_t* context = NULL;
    uint8_t* okm = NULL;
    size_t secret_len = 0u, label_len = 0u, context_len = 0u;
    int64_t ok = 0;

    if (spl_crypto_read_u8_array(secret_val, &secret, &secret_len) != 0 ||
        spl_crypto_read_u8_array(label_val, &label, &label_len) != 0 ||
        spl_crypto_read_u8_array(context_val, &context, &context_len) != 0) {
        goto cleanup;
    }
    okm = (uint8_t*)malloc(out_len ? out_len : 1u);
    if (!okm) goto cleanup;
    if (spl_tls13_hkdf_expand_label_raw(
            secret, secret_len, label, label_len, context, context_len, okm, out_len) != 0) {
        goto cleanup;
    }
    ok = spl_crypto_write_u8_array_exact(out_val, okm, out_len);

cleanup:
    if (okm) {
        spl_crypto_zeroize(okm, out_len ? out_len : 1u);
        free(okm);
    }
    if (secret) {
        spl_crypto_zeroize(secret, secret_len);
        free(secret);
    }
    if (label) free(label);
    if (context) {
        spl_crypto_zeroize(context, context_len);
        free(context);
    }
    return ok;
}

int64_t rt_tls13_hkdf_expand_label_derived(int64_t secret_val, int64_t context_val) {
    return spl_tls13_hkdf_expand_fixed(secret_val, (const uint8_t*)"derived", 7u, 1, context_val, 32u);
}

int64_t rt_tls13_hkdf_expand_label_key(int64_t secret_val) {
    return spl_tls13_hkdf_expand_fixed(secret_val, (const uint8_t*)"key", 3u, 0, 0, 16u);
}

int64_t rt_tls13_hkdf_expand_label_iv(int64_t secret_val) {
    return spl_tls13_hkdf_expand_fixed(secret_val, (const uint8_t*)"iv", 2u, 0, 0, 12u);
}

int64_t rt_tls13_hkdf_expand_label_finished(int64_t secret_val) {
    return spl_tls13_hkdf_expand_fixed(secret_val, (const uint8_t*)"finished", 8u, 0, 0, 32u);
}

int64_t rt_tls13_hkdf_expand_label_client_hs(int64_t secret_val, int64_t context_val) {
    return spl_tls13_hkdf_expand_fixed(secret_val, (const uint8_t*)"c hs traffic", 12u, 1, context_val, 32u);
}

int64_t rt_tls13_hkdf_expand_label_server_hs(int64_t secret_val, int64_t context_val) {
    return spl_tls13_hkdf_expand_fixed(secret_val, (const uint8_t*)"s hs traffic", 12u, 1, context_val, 32u);
}

int64_t rt_tls13_hkdf_expand_label_client_app(int64_t secret_val, int64_t context_val) {
    return spl_tls13_hkdf_expand_fixed(secret_val, (const uint8_t*)"c ap traffic", 12u, 1, context_val, 32u);
}

int64_t rt_tls13_hkdf_expand_label_server_app(int64_t secret_val, int64_t context_val) {
    return spl_tls13_hkdf_expand_fixed(secret_val, (const uint8_t*)"s ap traffic", 12u, 1, context_val, 32u);
}

#endif /* SPL_RUNTIME_CRYPTO_SFFI_V2_IMPL_H */
