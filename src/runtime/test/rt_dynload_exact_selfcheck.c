/*
 * Selfcheck for 4-OS exact TOCTOU-safe DSO admission in runtime_dynload.c
 * (spl_dynlib_admit_exact_v1, spl_dynlib_admit_exact_checked_v1).
 *
 * Compile and run on Linux/FreeBSD/macOS:
 *   cc -std=c11 -Wall -Wextra -Werror -D_GNU_SOURCE -I src/runtime \
 *     src/runtime/runtime_dynload.c src/runtime/test/rt_dynload_exact_selfcheck.c \
 *     -ldl -o /tmp/rt_dynload_exact_selfcheck && timeout 15s /tmp/rt_dynload_exact_selfcheck
 */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef _WIN32
#include <dlfcn.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

#include "runtime.h"

/* Runtime stubs needed when linking runtime_dynload.c standalone. */
const char *rt_interp_cstr(int64_t value) {
    return (const char *)(intptr_t)value;
}
int64_t rt_array_len(SplArray *array) { (void)array; return 0; }
int64_t rt_array_get(SplArray *array, int64_t index) {
    (void)array; (void)index; return 0;
}
int8_t rt_array_set(SplArray *array, int64_t index, int64_t value) {
    (void)array; (void)index; (void)value; return 0;
}
int64_t rt_value_as_int(int64_t value) { return value; }
int64_t rt_value_int(int64_t value) { return value; }
int64_t rt_string_len(int64_t value) { (void)value; return -1; }
const uint8_t *rt_string_data(int64_t value) { (void)value; return NULL; }
int64_t rt_string_new(const uint8_t *bytes, uint64_t len) { (void)bytes; (void)len; return 0; }
SplArray *rt_array_new(int64_t cap) { (void)cap; return NULL; }
int8_t rt_array_push(SplArray *array, int64_t value) { (void)array; (void)value; return 0; }
int64_t rt_tuple_new(int64_t count) { (void)count; return 0; }
int8_t rt_tuple_set(int64_t tuple, int64_t index, int64_t value) {
    (void)tuple; (void)index; (void)value; return 0;
}
int64_t rt_value_nil(void) { return 3; }
int rt_sha256_file_raw_v1(const char *path, uint8_t out[32]) {
    (void)path;
    if (out) memset(out, 0, 32);
    return 0;
}

static int g_failures = 0;
static int g_checks = 0;

static void check(const char *label, int cond) {
    g_checks++;
    if (!cond) {
        fprintf(stderr, "FAIL: %s\n", label);
        g_failures++;
    }
}

#ifndef _WIN32
/* Standalone SHA-256 over a file to compute expected digest independently. */
static uint32_t sc_rotr(uint32_t v, unsigned bits) {
    return (v >> bits) | (v << (32u - bits));
}

static void sc_sha256_block(uint32_t st[8], const uint8_t blk[64]) {
    static const uint32_t k[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
        0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
        0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
        0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
        0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
        0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
        0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
        0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
        0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
    };
    uint32_t w[64], a, b, c, d, e, f, g, h;
    for (size_t i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)blk[i * 4] << 24) | ((uint32_t)blk[i * 4 + 1] << 16) |
               ((uint32_t)blk[i * 4 + 2] << 8) | (uint32_t)blk[i * 4 + 3];
    }
    for (size_t i = 16; i < 64; ++i) {
        uint32_t s0 = sc_rotr(w[i - 15], 7) ^ sc_rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = sc_rotr(w[i - 2], 17) ^ sc_rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    a = st[0]; b = st[1]; c = st[2]; d = st[3];
    e = st[4]; f = st[5]; g = st[6]; h = st[7];
    for (size_t i = 0; i < 64; ++i) {
        uint32_t S1 = sc_rotr(e, 6) ^ sc_rotr(e, 11) ^ sc_rotr(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + k[i] + w[i];
        uint32_t S0 = sc_rotr(a, 2) ^ sc_rotr(a, 13) ^ sc_rotr(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    st[0] += a; st[1] += b; st[2] += c; st[3] += d;
    st[4] += e; st[5] += f; st[6] += g; st[7] += h;
}

static int sc_sha256_file_hex(const char *path, char out_hex[65]) {
    static const char hex[] = "0123456789abcdef";
    uint32_t st[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    uint8_t buf[64] = {0};
    size_t blen = 0;
    uint64_t total_bits = 0;
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0;
    for (;;) {
        uint8_t chunk[4096];
        size_t n = fread(chunk, 1, sizeof(chunk), fp);
        if (n == 0) break;
        total_bits += (uint64_t)n * 8u;
        size_t off = 0;
        if (blen > 0) {
            size_t take = 64u - blen;
            if (take > n) take = n;
            memcpy(buf + blen, chunk, take);
            blen += take;
            off += take;
            if (blen == 64u) { sc_sha256_block(st, buf); blen = 0; }
        }
        while (off + 64u <= n) { sc_sha256_block(st, chunk + off); off += 64u; }
        if (off < n) {
            blen = n - off;
            memcpy(buf, chunk + off, blen);
        }
    }
    fclose(fp);
    buf[blen++] = 0x80u;
    if (blen > 56u) {
        while (blen < 64u) buf[blen++] = 0;
        sc_sha256_block(st, buf);
        blen = 0;
    }
    while (blen < 56u) buf[blen++] = 0;
    for (size_t i = 0; i < 8; ++i)
        buf[56u + i] = (uint8_t)((total_bits >> ((7u - i) * 8u)) & 0xffu);
    sc_sha256_block(st, buf);
    for (size_t i = 0; i < 8; ++i) {
        uint32_t v = st[i];
        out_hex[i * 8 + 0] = hex[(v >> 28) & 0xf];
        out_hex[i * 8 + 1] = hex[(v >> 24) & 0xf];
        out_hex[i * 8 + 2] = hex[(v >> 20) & 0xf];
        out_hex[i * 8 + 3] = hex[(v >> 16) & 0xf];
        out_hex[i * 8 + 4] = hex[(v >> 12) & 0xf];
        out_hex[i * 8 + 5] = hex[(v >> 8) & 0xf];
        out_hex[i * 8 + 6] = hex[(v >> 4) & 0xf];
        out_hex[i * 8 + 7] = hex[v & 0xf];
    }
    out_hex[64] = '\0';
    return 1;
}

#define SC_CONSTRUCTOR_MARKER_ENV "RT_DYNLOAD_EXACT_SELFCHECK_MARKER"

static int sc_build_probe_dso(const char *c_path, const char *so_path, int value,
                              int constructor_marker) {
    FILE *fp = fopen(c_path, "w");
    if (!fp) return 0;
    if (constructor_marker) {
        fputs("#include <stdio.h>\n"
              "#include <stdlib.h>\n"
              "__attribute__((constructor)) static void mark_admission(void) {\n"
              "    const char *path = getenv(\"" SC_CONSTRUCTOR_MARKER_ENV "\");\n"
              "    if (!path) return;\n"
              "    FILE *marker = fopen(path, \"ab\");\n"
              "    if (!marker) return;\n"
              "    fputs(\"constructor-ran\\n\", marker);\n"
              "    fclose(marker);\n"
              "}\n", fp);
    }
    fprintf(fp, "int exact_probe_v1(void) { return %d; }\n", value);
    fclose(fp);
    const char *cc = getenv("CC");
    if (!cc || !cc[0]) cc = "cc";
    pid_t pid = fork();
    if (pid < 0) return 0;
    if (pid == 0) {
        execlp(cc, cc, "-std=c11", "-fPIC", "-shared", c_path, "-o", so_path, (char *)NULL);
        _exit(127);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) return 0;
    return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

static int sc_marker_absent(const char *path) {
    struct stat st;
    return lstat(path, &st) != 0 && errno == ENOENT;
}

static int sc_marker_written_once(const char *path) {
    static const char expected[] = "constructor-ran\n";
    char actual[sizeof(expected)];
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0;
    size_t len = fread(actual, 1, sizeof(actual), fp);
    int matches = len == sizeof(expected) - 1 && feof(fp) && !ferror(fp) &&
                  memcmp(actual, expected, len) == 0;
    fclose(fp);
    return matches;
}

typedef int (*probe_fn_t)(void);
#endif

int main(void) {
#if defined(_WIN32)
    printf("rt_dynload_exact_selfcheck: SKIP (POSIX DSO selfcheck; Windows paths verified in unit tests)\n");
    return 0;
#else
    const char *tmp = getenv("TMPDIR");
    char dir[512];
    snprintf(dir, sizeof(dir), "%s/rt-dynload-exact-XXXXXX",
             (tmp && tmp[0]) ? tmp : "/tmp");
    if (!mkdtemp(dir)) {
        fprintf(stderr, "FAIL: mkdtemp(%s): %s\n", dir, strerror(errno));
        return 1;
    }

    char c_a[600], c_b[600], so_a[600], so_b[600], so_sym[600], so_missing[600];
    char marker[600];
    snprintf(c_a, sizeof(c_a), "%s/a.c", dir);
    snprintf(c_b, sizeof(c_b), "%s/b.c", dir);
    snprintf(so_a, sizeof(so_a), "%s/libprobe_a.so", dir);
    snprintf(so_b, sizeof(so_b), "%s/libprobe_b.so", dir);
    snprintf(so_sym, sizeof(so_sym), "%s/libprobe_link.so", dir);
    snprintf(so_missing, sizeof(so_missing), "%s/nonexistent.so", dir);
    snprintf(marker, sizeof(marker), "%s/constructor.marker", dir);
    if (setenv(SC_CONSTRUCTOR_MARKER_ENV, marker, 1) != 0) {
        fprintf(stderr, "FAIL: set constructor marker path: %s\n", strerror(errno));
        rmdir(dir);
        return 1;
    }

    check("build probe_a.so", sc_build_probe_dso(c_a, so_a, 42, 1));
    check("build probe_b.so", sc_build_probe_dso(c_b, so_b, 99, 0));

    char hex_a[65] = {0}, hex_b[65] = {0};
    check("sha256 probe_a.so", sc_sha256_file_hex(so_a, hex_a));
    check("sha256 probe_b.so", sc_sha256_file_hex(so_b, hex_b));
    check("distinct digests", strcmp(hex_a, hex_b) != 0);

    /* 1. Missing artifact -> status 2 (ArtifactAbsent) */
    int64_t handle = 123;
    int64_t rc = spl_dynlib_admit_exact_v1(so_missing, hex_a, &handle);
    check("missing artifact returns 2", rc == 2 && handle == 0);

    /* 2. Empty path -> status 2 */
    handle = 123;
    rc = spl_dynlib_admit_exact_v1("", hex_a, &handle);
    check("empty path returns 2", rc == 2 && handle == 0);

    /* 3. Directory -> status 3 (DigestUnreadable) */
    handle = 123;
    rc = spl_dynlib_admit_exact_v1(dir, hex_a, &handle);
    check("directory rejected with status 3", rc == 3 && handle == 0);

    /* 4. Symlink -> status 3 (O_NOFOLLOW fails closed) */
    check("create symlink", symlink(so_a, so_sym) == 0);
    handle = 123;
    rc = spl_dynlib_admit_exact_v1(so_sym, hex_a, &handle);
    check("symlink rejected with status 3", rc == 3 && handle == 0);

    /* 5. Wrong digest -> status 4 (DigestMismatch) */
    handle = 123;
    rc = spl_dynlib_admit_exact_v1(so_a, hex_b, &handle);
    int wrong_digest_refused = rc == 4 && handle == 0 && sc_marker_absent(marker);
    check("wrong digest rejected with status 4 before constructor", wrong_digest_refused);

    /* 6. Malformed digest -> status 4 */
    handle = 123;
    rc = spl_dynlib_admit_exact_v1(so_a, "not-64-hex", &handle);
    int malformed_digest_refused = rc == 4 && handle == 0 && sc_marker_absent(marker);
    check("malformed digest rejected with status 4 before constructor", malformed_digest_refused);

    /* 7. Exact valid admission succeeds & executes exact probe_a (42) */
    handle = 0;
    rc = spl_dynlib_admit_exact_v1(so_a, hex_a, &handle);
    int exact_admission_marked = rc == 0 && handle != 0 && sc_marker_written_once(marker);
    check("exact admission succeeds and writes exactly one constructor marker",
          exact_admission_marked);
    if (handle != 0) {
        int64_t sym = 0;
        check("resolve exact_probe_v1",
              spl_dlsym_checked(handle, (int64_t)(intptr_t)"exact_probe_v1", &sym) == 0 && sym != 0);
        if (sym != 0) {
            probe_fn_t fn = NULL;
            *(void **)(&fn) = (void *)(intptr_t)sym;
            check("probe returns 42", fn() == 42);
        }
        check("dlclose admitted handle", spl_dlclose(handle) == 0);
    }

    unsetenv(SC_CONSTRUCTOR_MARKER_ENV);
    if (wrong_digest_refused && malformed_digest_refused && exact_admission_marked) {
        puts("constructor-marker wrong_digest=absent malformed_digest=absent exact_admission=one");
    }

    /* 8. Checked tagged wrapper works identically and resists pathname swap */
    handle = 0;
    rc = spl_dynlib_admit_exact_checked_v1(
        (int64_t)(intptr_t)so_a, (int64_t)(intptr_t)hex_a, &handle);
    check("checked wrapper succeeds before swap", rc == 0 && handle != 0);
    check("overwrite so_a path with so_b after admission", rename(so_b, so_a) == 0);
    if (handle != 0) {
        int64_t sym = 0;
        check("resolve exact_probe_v1 after path swap",
              spl_dlsym_checked(handle, (int64_t)(intptr_t)"exact_probe_v1", &sym) == 0 && sym != 0);
        if (sym != 0) {
            probe_fn_t fn = NULL;
            *(void **)(&fn) = (void *)(intptr_t)sym;
            check("admitted handle still executes original 42, not swapped 99", fn() == 42);
        }
        check("dlclose after swap", spl_dlclose(handle) == 0);
    }

    /* 9. Now so_a on disk holds probe_b; admitting with hex_a fails closed */
    handle = 123;
    rc = spl_dynlib_admit_exact_v1(so_a, hex_a, &handle);
    check("swapped path rejected against stale hex_a", rc == 4 && handle == 0);

    /* 10. Repeated failures leak no low descriptors */
    int fd_before = open("/dev/null", O_RDONLY);
    close(fd_before);
    for (int i = 0; i < 8; ++i) {
        int64_t dummy = 0;
        (void)spl_dynlib_admit_exact_v1(so_sym, hex_a, &dummy);
        (void)spl_dynlib_admit_exact_v1(so_a, hex_a, &dummy);
    }
    int fd_after = open("/dev/null", O_RDONLY);
    check("failure paths leak zero fds", fd_before == fd_after);
    close(fd_after);

    unlink(so_sym);
    unlink(so_a);
    unlink(so_b);
    unlink(c_a);
    unlink(c_b);
    unlink(marker);
    rmdir(dir);

    printf("rt_dynload_exact_selfcheck: %s (%d checks, %d failures)\n",
           g_failures == 0 ? "PASS" : "FAIL", g_checks, g_failures);
    return g_failures == 0 ? 0 : 1;
#endif
}
