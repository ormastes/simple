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
    int64_t res = (int64_t)(uintptr_t)rt_byte_array_new_len(0);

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
    int64_t res = (int64_t)(uintptr_t)rt_byte_array_new_len(0);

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

#endif /* SPL_RUNTIME_CRYPTO_SFFI_V2_IMPL_H */
