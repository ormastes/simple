/*
 * AES-256-GCM core (src/runtime/runtime_aes256_gcm_core_impl.h), both backends.
 *
 *   -DWITH_OPENSSL   compare every random case with libcrypto (hosted)
 *   -DFREESTANDING   no libc: raw Linux system calls, runs under qemu-user
 *   argv: none = all cases; "bench" = MB/s per backend (hosted)
 *
 * Prints "transcript <hex>", a hash over all outputs. The transcript of a run
 * that was compared with OpenSSL is the reference for one that cannot be.
 */
#include <stddef.h>
#include <stdint.h>
#ifdef FREESTANDING
void* memset(void* p, int c, size_t n) { uint8_t* d = p; while (n--) *d++ = (uint8_t)c; return p; }
void* memcpy(void* p, const void* q, size_t n) { uint8_t* d = p; const uint8_t* s = q; while (n--) *d++ = *s++; return p; }
#else
#include <stdio.h>
#include <string.h>
#include <time.h>
#endif
#include "../../../src/runtime/runtime_aes256_gcm_core_impl.h"
#ifdef WITH_OPENSSL
#include <openssl/evp.h>
#endif

#define MAX_LEN 100000
static uint8_t key[32], nonce[12], aad[1024], plain[MAX_LEN], sealed[MAX_LEN], opened[MAX_LEN];
static int failures;

#ifdef FREESTANDING
static long sys3(long n, long a, long b, long c) {
    long r;
#if defined(__x86_64__)
    __asm__ __volatile__("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory");
#elif defined(__aarch64__)
    register long x8 __asm__("x8") = n; register long x0 __asm__("x0") = a;
    register long x1 __asm__("x1") = b; register long x2 __asm__("x2") = c;
    __asm__ __volatile__("svc 0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2) : "memory");
    r = x0;
#endif
    return r;
}
#if defined(__x86_64__)
#define SYS_WRITE 1
#define SYS_EXIT 60
#else
#define SYS_WRITE 64
#define SYS_EXIT 93
#endif
unsigned long getauxval(unsigned long type) { (void)type; return 0; }
static void say(const char* s) { size_t n = 0; while (s[n]) n++; sys3(SYS_WRITE, 1, (long)s, (long)n); }
#else
static void say(const char* s) { fputs(s, stdout); }
#endif

static void say_hex(const uint8_t* p, size_t n) {
    char two[3] = {0};
    for (size_t i = 0; i < n; i++) {
        two[0] = "0123456789abcdef"[p[i] >> 4];
        two[1] = "0123456789abcdef"[p[i] & 15];
        say(two);
    }
}

static void check(int ok, const char* what) {
    if (ok) return;
    failures++;
    say("FAIL ");
    say(what);
    say("\n");
}

static int same(const uint8_t* a, const uint8_t* b, size_t n) {
    while (n--) if (*a++ != *b++) return 0;
    return 1;
}

static uint64_t rng = 0x243f6a8885a308d3ull;
static uint64_t next(void) {
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
    return rng * 0x2545f4914f6cdd1dull;
}
static void fill(uint8_t* p, size_t n) { for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(next() >> 32); }

/* The transcript hash is itself a GCM tag over all outputs so far. */
static uint8_t transcript[16];
static void record(const uint8_t* data, size_t n) {
    static const uint8_t k[32], iv[12];
    spl_aes256_gcm_seal(0, k, iv, transcript, 16, data, n, opened, transcript);
}

/* Bitwise AES S-box from its definition, to check the circuit on every byte. */
static uint8_t gmul(uint8_t a, uint8_t b) {
    uint8_t r = 0;
    while (b) { if (b & 1) r ^= a; a = (uint8_t)(a << 1 ^ (a & 0x80 ? 0x1b : 0)); b >>= 1; }
    return r;
}
static void test_sbox(void) {
    int ok = 1;
    for (int x = 0; x < 256; x++) {
        uint8_t inv = 0, want = 0x63;
        for (int y = 1; y < 256 && x; y++) if (gmul((uint8_t)x, (uint8_t)y) == 1) inv = (uint8_t)y;
        for (int i = 0; i < 5; i++) want ^= (uint8_t)(inv << i | inv >> (8 - i));
        uint64_t q[8] = {0};
        q[0] = (uint64_t)x * 0x0101010101010101ull;
        spl_aes_bs_transpose(q);
        spl_aes_bs_sbox(q);
        spl_aes_bs_transpose(q);
        if (q[0] != want * 0x0101010101010101ull) ok = 0;
    }
    check(ok, "S-box circuit");
}

/* FIPS 197 C.3; GCM spec test cases 13 to 16 (McGrew and Viega, also NIST CAVP). */
static uint8_t nib(char c) { return (uint8_t)(c <= '9' ? c - '0' : c - 'a' + 10); }
static size_t hex(uint8_t* out, const char* s) {
    size_t n = 0;
    for (; s[0]; s += 2) out[n++] = (uint8_t)(nib(s[0]) << 4 | nib(s[1]));
    return n;
}
static void vector(int hw, const char* name, const char* k, const char* iv, const char* p, const char* a,
                   const char* c, const char* t) {
    uint8_t want[64], want_tag[16], tag[16];
    hex(key, k); hex(nonce, iv);
    size_t n = hex(plain, p), an = hex(aad, a);
    hex(want, c); hex(want_tag, t);
    check(spl_aes256_gcm_seal(hw, key, nonce, aad, an, plain, n, sealed, tag) == 0 && same(sealed, want, n) &&
              same(tag, want_tag, 16), name);
    check(spl_aes256_gcm_open(hw, key, nonce, aad, an, want, n, want_tag, opened) == 0 && same(opened, plain, n), name);
}
static void test_vectors(int hw) {
    const char* zk = "0000000000000000000000000000000000000000000000000000000000000000";
    const char* fk = "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308";
    const char* fp = "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525"
                     "b16aedf5aa0de657ba637b391aafd255";
    const char* fc = "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa8cb08e48590dbb3da7b08b1056828838"
                     "c5f61e6393ba7a0abcc9f662898015ad";
    char shortp[121], shortc[121];
    for (int i = 0; i < 120; i++) { shortp[i] = fp[i]; shortc[i] = fc[i]; }
    shortp[120] = shortc[120] = 0;
    vector(hw, "GCM test case 13", zk, "000000000000000000000000", "", "", "", "530f8afbc74536b9a963b4f1c4cb738b");
    vector(hw, "GCM test case 14", zk, "000000000000000000000000", "00000000000000000000000000000000", "",
           "cea7403d4d606b6e074ec5d3baf39d18", "d0d1c8a799996bf0265b98b5d48ab919");
    vector(hw, "GCM test case 15", fk, "cafebabefacedbaddecaf888", fp, "", fc, "b094dac5d93471bdec1a502270e3cc6c");
    vector(hw, "GCM test case 16", fk, "cafebabefacedbaddecaf888", shortp, "feedfacedeadbeeffeedfacedeadbeefabaddad2",
           shortc, "76fc6ece0f4e1768cddf8853bb2d551b");
}

#ifdef WITH_OPENSSL
static void openssl_seal(size_t an, size_t n, uint8_t* out, uint8_t tag[16]) {
    int l;
    EVP_CIPHER_CTX* c = EVP_CIPHER_CTX_new();
    EVP_EncryptInit_ex(c, EVP_aes_256_gcm(), NULL, key, nonce);
    if (an) EVP_EncryptUpdate(c, NULL, &l, aad, (int)an);
    if (n) EVP_EncryptUpdate(c, out, &l, plain, (int)n);
    EVP_EncryptFinal_ex(c, out + n, &l);
    EVP_CIPHER_CTX_ctrl(c, EVP_CTRL_GCM_GET_TAG, 16, tag);
    EVP_CIPHER_CTX_free(c);
}
#endif

/* opened must still hold its marker bytes: no plaintext after a refusal. */
static void refused(int hw, size_t an, const uint8_t* ct, size_t n, const uint8_t* tag, const char* what) {
    int untouched = 1;
    memset(opened, 0xa5, n);
    int rc = spl_aes256_gcm_open(hw, key, nonce, aad, an, ct, n, tag, opened);
    for (size_t i = 0; i < n; i++) if (opened[i] != 0xa5) untouched = 0;
    check(rc == SPL_AES_GCM_TAG_MISMATCH && untouched, what);
}

static void random_case(int c) {
    size_t n = c < 300 ? (size_t)c : (size_t)(next() % (MAX_LEN - 16 + 1));
    size_t an = c % 7 == 0 ? 0 : (size_t)(next() % (sizeof(aad) + 1));
    uint8_t tag[16];
    fill(key, 32); fill(nonce, 12); fill(aad, an); fill(plain, n);
    int backends = spl_aes_gcm_hw_available() ? 2 : 1;
    uint64_t draws = rng;
    for (int hw = 0; hw < backends; hw++) {
        uint8_t t[16];
        rng = draws; /* the same draws however many backends run */
        static uint8_t first[MAX_LEN];
        check(spl_aes256_gcm_seal(hw, key, nonce, aad, an, plain, n, sealed, t) == 0, "seal");
#ifdef WITH_OPENSSL
        static uint8_t want[MAX_LEN];
        uint8_t want_tag[16];
        openssl_seal(an, n, want, want_tag);
        check(same(sealed, want, n) && same(t, want_tag, 16), hw ? "hardware = OpenSSL" : "portable = OpenSSL");
#endif
        if (hw == 0) {
            memcpy(first, sealed, n);
            memcpy(tag, t, 16);
        } else {
            check(same(sealed, first, n) && same(t, tag, 16), "hardware = portable");
        }
        memset(opened, 0xa5, n);
        check(spl_aes256_gcm_open(hw, key, nonce, aad, an, sealed, n, t, opened) == 0 && same(opened, plain, n), "open");
        t[next() % 16] ^= (uint8_t)(1u << next() % 8);
        refused(hw, an, sealed, n, t, "altered tag");
        memcpy(t, tag, 16);
        if (n) {
            size_t at = (size_t)(next() % n);
            sealed[at] ^= 0x10;
            refused(hw, an, sealed, n, t, "altered data");
            sealed[at] ^= 0x10;
            refused(hw, an, sealed, n - 1, t, "shortened data");
        }
        if (an) {
            size_t at = (size_t)(next() % an);
            aad[at] ^= 1;
            refused(hw, an, sealed, n, t, "altered AAD");
            aad[at] ^= 1;
        }
        memcpy(opened, sealed, n); /* in place */
        check(spl_aes256_gcm_open(hw, key, nonce, aad, an, opened, n, t, opened) == 0 && same(opened, plain, n), "in place");
    }
    record(sealed, n);
    record(tag, 16);
}

static int run_cases(int random_cases) {
    int backends = spl_aes_gcm_hw_available() ? 2 : 1;
    test_sbox();
    for (int hw = 0; hw < backends; hw++) test_vectors(hw);
    for (int c = 0; c < random_cases; c++) random_case(c);
    say(backends == 2 ? "backends portable hardware\n" : "backends portable\n");
    say("transcript ");
    say_hex(transcript, 16);
    say(failures ? "\nFAILED\n" : "\npassed\n");
    return failures != 0;
}

#ifdef FREESTANDING
#if defined(__x86_64__)
__asm__(".globl _start\n_start: call start_c\n"); /* aligns the stack as a call does */
#else
__asm__(".globl _start\n_start: b start_c\n");
#endif
__attribute__((used)) void start_c(void) {
    int rc = run_cases(500);
    sys3(SYS_EXIT, rc, 0, 0);
    for (;;) { }
}
#else
static void bench(void) {
    size_t sizes[3] = {64, 1500, 32768};
    fill(plain, MAX_LEN);
    for (int hw = 0; hw <= spl_aes_gcm_hw_available(); hw++) {
        for (int i = 0; i < 3; i++) {
            uint8_t tag[16];
            struct timespec a, b;
            double s = 0;
            long rounds = 0;
            clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &a);
            while (s < 0.5) {
                for (int j = 0; j < 20; j++) spl_aes256_gcm_seal(hw, key, nonce, aad, 4, plain, sizes[i], sealed, tag);
                rounds += 20;
                clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &b);
                s = (double)(b.tv_sec - a.tv_sec) + (double)(b.tv_nsec - a.tv_nsec) / 1e9;
            }
            printf("%s %6zu bytes: %8.1f MB/s\n", hw ? "hardware" : "portable", sizes[i], (double)rounds * (double)sizes[i] / s / 1e6);
        }
    }
}
int main(int argc, char** argv) {
    (void)argv;
    if (argc > 1) { bench(); return 0; }
    return run_cases(500);
}
#endif
