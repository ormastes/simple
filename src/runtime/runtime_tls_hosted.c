/*
 * Hosted TLS/web ABI supplement.
 *
 * This translation unit is intentionally separate from runtime.c: it is
 * linked only into the hosted web runtime capsule. RSA decryption and random
 * bytes require the selected OpenSSL provider; there is no stub or weak
 * fallback in this file.
 *
 * Returned strings are malloc-owned and NUL terminated, matching the legacy
 * C-string ABI consumed by the hosted Simple runtime.
 */

#include "runtime_oom_private.h"
#include "runtime.h"
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include <openssl/bio.h>
#include <openssl/evp.h>
#include <openssl/opensslv.h>
#include <openssl/pem.h>
#include <openssl/rand.h>
#include <openssl/rsa.h>

const char *rt_byte_char(int64_t value) {
    char *result = (char *)rt_oom_malloc("text", 2);
    result[0] = (char)(unsigned char)(value & 0xff);
    result[1] = '\0';
    return result;
}

int64_t rt_random_i64(void) {
    int64_t result;
    if (RAND_bytes((unsigned char *)&result, (int)sizeof(result)) != 1) {
        /* The ABI has no recoverable error channel. Never return weak or
         * predictable bytes when the system CSPRNG fails. */
        abort();
    }
    return result;
}

const char *rt_rsa_decrypt_with_len(const char *ciphertext, int64_t ct_len,
                                    const char *private_key_pem, int64_t pk_len,
                                    int64_t *out_len) {
    BIO *key_bio = NULL;
    EVP_PKEY *private_key = NULL;
    EVP_PKEY_CTX *context = NULL;
    unsigned char *plaintext = NULL;
    char *empty = NULL;
    const char *result = NULL;
    size_t plaintext_len = 0;
    size_t ciphertext_len;
    size_t key_len;

    if (out_len) *out_len = 0;

    if (!ciphertext || !private_key_pem || ct_len <= 0 || pk_len <= 0) goto done;
    ciphertext_len = (size_t)ct_len;
    key_len = (size_t)pk_len;
    if (ciphertext_len == 0 || ciphertext_len > INT_MAX ||
        key_len == 0 || key_len > INT_MAX) {
        goto done;
    }

    key_bio = BIO_new_mem_buf(private_key_pem, (int)key_len);
    if (!key_bio) goto done;
    private_key = PEM_read_bio_PrivateKey(key_bio, NULL, NULL, NULL);
    if (!private_key) {
        /* Also accept binary PKCS#8 / PKCS#1 DER keys (config.private_key.raw_der). */
        const unsigned char *der_start = (const unsigned char *)private_key_pem;
        const unsigned char *der_ptr = der_start;
        private_key = d2i_AutoPrivateKey(NULL, &der_ptr, (long)key_len);
        if (private_key &&
            (der_ptr != der_start + key_len ||
             EVP_PKEY_base_id(private_key) != EVP_PKEY_RSA)) {
            EVP_PKEY_free(private_key);
            private_key = NULL;
        }
    }
    if (!private_key) goto done;

    context = EVP_PKEY_CTX_new(private_key, NULL);
    if (!context || EVP_PKEY_decrypt_init(context) <= 0 ||
        EVP_PKEY_CTX_set_rsa_padding(context, RSA_PKCS1_PADDING) <= 0) {
        goto done;
    }
    /* Implicit rejection stays on where OpenSSL has it (3.2+ and backports):
     * bad padding gives a random plaintext of any length, not an error, so the
     * time does not tell whether the padding was right. The caller must check
     * the content (usable_pre_master_secret). */

    if (EVP_PKEY_decrypt(context, NULL, &plaintext_len,
                         (const unsigned char *)ciphertext,
                         ciphertext_len) <= 0 ||
        plaintext_len == SIZE_MAX) {
        goto done;
    }

    plaintext = (unsigned char *)rt_oom_malloc("rsa plaintext", plaintext_len + 1);
    if (EVP_PKEY_decrypt(context, plaintext, &plaintext_len,
                         (const unsigned char *)ciphertext,
                         ciphertext_len) <= 0 ||
        plaintext_len == SIZE_MAX) {
        goto done;
    }
    plaintext[plaintext_len] = '\0';
    result = (const char *)plaintext;
    plaintext = NULL;
    if (out_len) *out_len = (int64_t)plaintext_len;

done:
    free(plaintext);
    EVP_PKEY_CTX_free(context);
    EVP_PKEY_free(private_key);
    BIO_free(key_bio);
    if (!result) {
        empty = (char *)rt_oom_malloc("text", 1);
        empty[0] = '\0';
        result = empty;
    }
    return result;
}

const char *rt_rsa_decrypt(const char *ciphertext,
                           const char *private_key_pem) {
    if (!ciphertext || !private_key_pem) {
        char *empty = (char *)rt_oom_malloc("text", 1);
        empty[0] = '\0';
        return empty;
    }
    return rt_rsa_decrypt_with_len(ciphertext, (int64_t)strlen(ciphertext),
                                   private_key_pem,
                                   (int64_t)strlen(private_key_pem), NULL);
}

const char *rt_wire_to_hex(const char *wire, int64_t wire_len) {
    char *result;
    size_t length;

    if (!wire || wire_len <= 0) {
        result = (char *)rt_oom_malloc("text", 1);
        result[0] = '\0';
        return result;
    }
    if ((uint64_t)wire_len > (SIZE_MAX - 1) / 2) abort();
    length = (size_t)wire_len;
    result = (char *)rt_oom_malloc("text", length * 2 + 1);
    rt__shared_hex_encode_into((const uint8_t *)wire, length, result);
    return result;
}

const char *rt_hex_to_wire(const char *hex) {
    char *result;
    size_t hex_len;
    size_t wire_len;

    if (!hex) hex = "";
    hex_len = strlen(hex);
    if ((hex_len & 1u) != 0 || hex_len == SIZE_MAX) goto invalid;
    wire_len = hex_len / 2;
    result = (char *)rt_oom_malloc("text", wire_len + 1);
    if (rt__shared_hex_decode_into(hex, wire_len, (uint8_t *)result) != 0) {
        free(result);
        goto invalid;
    }
    result[wire_len] = '\0';
    return result;

invalid:
    result = (char *)rt_oom_malloc("text", 1);
    result[0] = '\0';
    return result;
}
