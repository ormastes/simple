/* A C runtime owns the arrays, the Rust runtime reads them (a hosted mixed
 * link). The C owner's rt_array_get returns a packed byte raw, not as a tagged
 * int, so a Rust reader that decodes rt_array_get refuses a [u8] (HTTP, TCP
 * and TLS writes) or, without an is_int check, reads each byte shifted right
 * by 3 (AES: wrong key, nonce and plaintext, no error). Run by
 * test/01_unit/runtime/mixed_link_packed_bytes_test.shs. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifdef REAL_C_OWNER
/* The arrays of src/runtime/runtime_native.c, linked in ahead of the archive. */
extern int64_t rt_byte_array_new(uint64_t capacity);
extern int64_t rt_array_new_with_cap_u64(int64_t capacity);
extern int8_t rt_array_push(int64_t array, int64_t tagged);
extern int64_t rt_aes128_encrypt_block_pure(int64_t key, int64_t block);

static int64_t owned(const void* data, int64_t len) {
    int64_t array = rt_byte_array_new((uint64_t)len);
    for (int64_t i = 0; i < len; ++i) rt_array_push(array, (int64_t)((const uint8_t*)data)[i] << 3);
    return array;
}

static int64_t owned_u64_packed(const uint8_t* data, int64_t len) {
    int64_t array = rt_array_new_with_cap_u64(len);
    for (int64_t i = 0; i < len; ++i) rt_array_push(array, (int64_t)data[i]);
    return array;
}
#else
typedef struct { int64_t len; uint8_t* data; } COwnedBytes;

static COwnedBytes owned_arrays[16];
static int owned_count;

static int64_t owned(const void* data, int64_t len) {
    COwnedBytes* a = &owned_arrays[owned_count++];
    a->len = len;
    a->data = (uint8_t*)(uintptr_t)data;
    return (int64_t)(uintptr_t)a;
}

/* As in runtime_native.c: only a registered array is ever dereferenced. */
static COwnedBytes* as_owned(int64_t value) {
    for (int i = 0; i < owned_count; ++i) {
        if (value == (int64_t)(uintptr_t)&owned_arrays[i]) return &owned_arrays[i];
    }
    return NULL;
}

int64_t rt_array_len(int64_t v) { COwnedBytes* a = as_owned(v); return a ? a->len : 0; }
int64_t rt_array_get(int64_t v, int64_t i) {
    COwnedBytes* a = as_owned(v);
    return a && i >= 0 && i < a->len ? a->data[i] : 3;
}
int rt_array_is_byte_packed(int64_t v) { return as_owned(v) != NULL; }
int64_t rt_array_data_ptr(int64_t v) { COwnedBytes* a = as_owned(v); return a ? (int64_t)(uintptr_t)a->data : 0; }
int64_t rt_array_bytes_basis_len(int64_t v) { COwnedBytes* a = as_owned(v); return a ? a->len : -1; }
int64_t rt_array_bytes_basis_ptr(int64_t v) { return rt_array_data_ptr(v); }
#endif

extern int64_t rt_string_new(const uint8_t* bytes, uint64_t len);
extern int64_t rt_browser_http_job_start(int64_t scheme, int64_t host, int64_t port, int64_t request, int64_t timeout_ms);
extern int64_t rt_tls13_aes128_gcm_encrypt(int64_t key, int64_t nonce, int64_t plaintext, int64_t aad);
extern int64_t rt_tls13_aes256_gcm_encrypt(int64_t key, int64_t nonce, int64_t plaintext, int64_t aad);
extern int64_t rt_tls13_ed25519_sign(int64_t seed, int64_t pubkey, int64_t message);
/* Not redirected here: reads the arrays that Rust built as results. */
extern int64_t rt_array_bytes_copy_checked(int64_t value, uint8_t* out, int64_t capacity);

static int64_t text(const char* s) { return rt_string_new((const uint8_t*)s, strlen(s)); }

static int64_t from_hex(const char* s, uint8_t* out) {
    int64_t n = (int64_t)strlen(s) / 2;
    for (int64_t i = 0; i < n; ++i) {
        unsigned byte = 0;
        sscanf(s + 2 * i, "%2x", &byte);
        out[i] = (uint8_t)byte;
    }
    return n;
}

static int64_t hex(const char* s) {
    static uint8_t pool[1024];
    static int64_t used;
    uint8_t* at = pool + used;
    int64_t n = from_hex(s, at);
    used += n;
    return owned(at, n);
}

static int expect(const char* name, int64_t result, const char* want_hex) {
    uint8_t want[256], got[256];
    int64_t w = from_hex(want_hex, want);
    int64_t n = rt_array_bytes_copy_checked(result, got, sizeof(got));
    int ok = n == w && memcmp(got, want, (size_t)n) == 0;
    printf("%s: %s (%lld bytes)\n", name, ok ? "ok" : n <= 0 ? "refused" : "WRONG OUTPUT", (long long)n);
    return ok ? 0 : 1;
}

int main(void) {
    static const char request[] = "GET / HTTP/1.0\r\n\r\n";
    int failed = 0;

    /* Port 9 need not answer: the request bytes are read before connecting. */
    int64_t job = rt_browser_http_job_start(text("http"), text("127.0.0.1"), 9,
                                            owned(request, (int64_t)sizeof(request) - 1), 200);
    printf("http request: %s\n", job > 0 ? "ok" : "refused");
    failed += job <= 0;

    /* GCM specification (McGrew and Viega) test cases 4 and 16. */
    int64_t nonce = hex("cafebabefacedbaddecaf888");
    int64_t aad = hex("feedfacedeadbeeffeedfacedeadbeefabaddad2");
    int64_t plain = hex("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72"
                        "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39");
    failed += expect("aes-128-gcm",
        rt_tls13_aes128_gcm_encrypt(hex("feffe9928665731c6d6a8f9467308308"), nonce, plain, aad),
        "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e"
            "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091"
            "5bc94fbc3221a5db94fae95ae7121a47");
    failed += expect("aes-256-gcm",
        rt_tls13_aes256_gcm_encrypt(
            hex("feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308"), nonce, plain, aad),
        "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa"
            "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662"
            "76fc6ece0f4e1768cddf8853bb2d551b");

#ifdef REAL_C_OWNER
    /* Regression (mixed_link_byte_array_readers_left_2026-12-24): a C-owned
     * u64-packed key [8, 16, 24, ..., 128] must not be decoded through C's
     * rt_array_get as tagged ints [1, 2, 3, ..., 16]. */
    static const uint8_t u64_key_bytes[16] = {
        8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128
    };
    failed += expect("aes-128-ecb u64-packed key",
        rt_aes128_encrypt_block_pure(
            owned_u64_packed(u64_key_bytes, 16),
            hex("00112233445566778899aabbccddeeff")),
        "1e56d1883e5cb89bf9203d5185bffb69");
#else /* runtime_native.c has its own body, which takes no text */
    /* RFC 8032 test 2, its one-byte message given as text: C answers length 0
     * for a value that is no array, which must not read as an empty message. */
    failed += expect("ed25519 text message",
        rt_tls13_ed25519_sign(
            hex("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"),
            hex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"), text("r")),
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
            "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00");
#endif
    return failed ? 1 : 0;
}
