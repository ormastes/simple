/* Standalone C selfcheck for Decision 36 (rt_array_u8_index_checked) and
 * core-C standalone CLI/compile bridge owners.
 *
 * Verifies:
 *   1. rt_array_u8_index_checked reads 0..len-1 and wraps -len..-1 across
 *      packed BYTES, U64_PACKED word-backed, and tagged [u8] arrays.
 *   2. rt_array_u8_index_checked traps (exit 1) with the exact canonical
 *      stderr diagnostic reporting the original un-normalized index on
 *      idx < -len, idx >= len, empty arrays, and NULL handles.
 *   3. Legacy rt_bytes_u8_at remains unchanged (wraps -len..-1, returns 0
 *      out of range).
 *   4. Under SIMPLE_CORE_C_STANDALONE, rt_cli_run_file, rt_cli_run_tests,
 *      rt_compile_to_native, and rt_compile_to_native_with_opt are defined
 *      and return fail-closed status / (false, message) tuples.
 *
 * Build + run (POSIX):
 *   clang -std=gnu11 -O1 -ffunction-sections -fdata-sections \
 *     -DSIMPLE_CORE_C_STANDALONE=1 -I src/runtime \
 *     src/runtime/test/rt_array_u8_index_checked_selfcheck.c \
 *     src/runtime/runtime_native.c \
 *     src/runtime/runtime_legacy_core.c \
 *     src/runtime/runtime_core_intrinsics.c \
 *     -Wl,--gc-sections -lm -lpthread -ldl -o /tmp/rt_array_u8_checked
 *   /tmp/rt_array_u8_checked
 */
#if defined(_WIN32)
#include <stdio.h>
int main(void) {
    puts("SKIP: rt_array_u8_index_checked_selfcheck is POSIX-only");
    return 77;
}
#else
#include "runtime.h"

#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static int failures = 0;
static int checks = 0;

#define CHECK(cond, fmt, ...)                                                 \
    do {                                                                      \
        checks++;                                                             \
        if (!(cond)) {                                                        \
            fprintf(stderr, "FAIL line %d: " fmt "\n", __LINE__, ##__VA_ARGS__); \
            failures++;                                                       \
        }                                                                     \
    } while (0)

static void expect_oob_trap(SplArray* array, int64_t idx, int64_t len, const char* label) {
    int fds[2];
    if (pipe(fds) != 0) {
        CHECK(0, "%s: pipe failed: %s", label, strerror(errno));
        return;
    }
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) {
        close(fds[0]);
        close(fds[1]);
        CHECK(0, "%s: fork failed", label);
        return;
    }
    if (pid == 0) {
        close(fds[0]);
        if (dup2(fds[1], STDERR_FILENO) < 0) _exit(98);
        close(fds[1]);
        (void)rt_array_u8_index_checked(array, idx);
        _exit(99);
    }
    close(fds[1]);
    char actual[256];
    char expected[128];
    size_t used = 0;
    int overflow = 0;
    for (;;) {
        char chunk[128];
        ssize_t n = read(fds[0], chunk, sizeof(chunk));
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) { overflow = 1; break; }
        if (n == 0) break;
        if ((size_t)n > sizeof(actual) - used) { overflow = 1; continue; }
        memcpy(actual + used, chunk, (size_t)n);
        used += (size_t)n;
    }
    close(fds[0]);
    int status = 0;
    pid_t waited;
    do { waited = waitpid(pid, &status, 0); } while (waited < 0 && errno == EINTR);
    int n = snprintf(expected, sizeof(expected),
                     "error: semantic: array index out of bounds: index is %lld but length is %lld\n",
                     (long long)idx, (long long)len);
    CHECK(waited == pid && WIFEXITED(status) && WEXITSTATUS(status) == 1,
          "%s (idx=%lld len=%lld): expected exit 1, status=%d",
          label, (long long)idx, (long long)len, status);
    CHECK(!overflow && n >= 0 && (size_t)n < sizeof(expected) &&
          used == (size_t)n && memcmp(actual, expected, used) == 0,
          "%s (idx=%lld len=%lld): stderr mismatch got='%.*s' want='%s'",
          label, (long long)idx, (long long)len, (int)used, actual, expected);
}

static void check_storage(SplArray* arr, const char* label) {
    const uint8_t want[4] = { 10, 24, 30, 248 };
    for (int64_t i = 0; i < 4; i++) {
        CHECK(rt_array_u8_index_checked(arr, i) == want[i],
              "%s: idx %lld expected %u", label, (long long)i, (unsigned)want[i]);
        CHECK(rt_array_u8_index_checked(arr, i - 4) == want[i],
              "%s: neg idx %lld expected %u", label, (long long)(i - 4), (unsigned)want[i]);
    }
    const int64_t oob[] = { -5, -100, INT64_MIN, 4, 5, 100, INT64_MAX };
    for (size_t i = 0; i < sizeof(oob) / sizeof(oob[0]); i++) {
        expect_oob_trap(arr, oob[i], 4, label);
    }
}

int main(void) {
    const uint8_t vals[4] = { 10, 24, 30, 248 };

    /* 1. Packed BYTES [u8] */
    SplArray* bytes = rt_byte_array_new(4);
    CHECK(bytes != NULL, "alloc bytes");
    for (int i = 0; i < 4; i++) CHECK(rt_typed_bytes_u8_push(bytes, vals[i]), "push byte %d", i);
    check_storage(bytes, "bytes");

    /* 2. Legacy rt_bytes_u8_at stays unchanged */
    CHECK(rt_bytes_u8_at(bytes, 0) == 10, "legacy pos 0");
    CHECK(rt_bytes_u8_at(bytes, -1) == 248, "legacy neg -1");
    CHECK(rt_bytes_u8_at(bytes, -4) == 10, "legacy neg -4");
    CHECK(rt_bytes_u8_at(bytes, -5) == 0, "legacy oob -5 returns 0");
    CHECK(rt_bytes_u8_at(bytes, 4) == 0, "legacy oob 4 returns 0");
    CHECK(rt_bytes_u8_at(bytes, INT64_MIN) == 0, "legacy oob INT64_MIN returns 0");
    CHECK(rt_bytes_u8_at(bytes, INT64_MAX) == 0, "legacy oob INT64_MAX returns 0");
    CHECK(rt_bytes_u8_at(NULL, 0) == 0, "legacy NULL returns 0");

    /* 3. Word-backed U64_PACKED [0u8; 4] */
    SplArray* words = rt_array_new_with_cap_u64(4);
    CHECK(words != NULL, "alloc words");
    for (int i = 0; i < 4; i++) CHECK(rt_typed_words_u64_push(words, vals[i]), "push word %d", i);
    check_storage(words, "u64_packed");

    /* 4. Tagged [u8] array */
    SplArray* tagged = rt_array_new(4);
    CHECK(tagged != NULL, "alloc tagged");
    for (int i = 0; i < 4; i++) CHECK(rt_array_push(tagged, rt_value_int(vals[i])), "push tagged %d", i);
    check_storage(tagged, "tagged");

    /* 4b. Tagged array with boxed wide integers (HeapInt) */
    SplArray* heap_ints = rt_array_new(2);
    CHECK(heap_ints != NULL, "alloc heap_ints");
    int64_t big_u = (int64_t)((1ULL << 62) | 0xF8ULL);
    int64_t big_i = -(1LL << 62) + 24;
    CHECK(rt_array_push(heap_ints, rt_value_u64(big_u)), "push wide u64");
    CHECK(rt_array_push(heap_ints, rt_value_int_wide(big_i)), "push wide i64");
    CHECK(rt_array_u8_index_checked(heap_ints, 0) == 0xF8, "wide u64 index 0");
    CHECK(rt_array_u8_index_checked(heap_ints, 1) == 24, "wide i64 index 1");
    CHECK(rt_array_u8_index_checked(heap_ints, -1) == 24, "wide i64 index -1");

    /* 5. Empty array and NULL handle */
    SplArray* empty = rt_byte_array_new(0);
    CHECK(empty != NULL, "alloc empty");
    expect_oob_trap(empty, 0, 0, "empty");
    expect_oob_trap(empty, -1, 0, "empty");
    expect_oob_trap(NULL, 0, 0, "null");
    expect_oob_trap(NULL, -1, 0, "null");

#if defined(SIMPLE_CORE_C_STANDALONE)
    /* 6. Core-C standalone CLI and compile-bridge owners */
    int64_t r_file = rt_cli_run_file(0, 0, 0, 0);
    int64_t r_tests = rt_cli_run_tests(0, 0, 0);
    CHECK(r_file == 1, "rt_cli_run_file returns 1");
    CHECK(r_tests == 1, "rt_cli_run_tests returns 1");

    int64_t tup1 = rt_compile_to_native(0, 0);
    int64_t tup2 = rt_compile_to_native_with_opt(0, 0, 0);
    CHECK(rt_tuple_len(tup1) == 2, "rt_compile_to_native tuple len 2");
    CHECK(rt_tuple_get(tup1, 0) == rt_value_bool(0), "rt_compile_to_native ok==false");
    CHECK(rt_string_len(rt_tuple_get(tup1, 1)) > 0, "rt_compile_to_native msg non-empty");
    CHECK(rt_tuple_len(tup2) == 2, "rt_compile_to_native_with_opt tuple len 2");
    CHECK(rt_tuple_get(tup2, 0) == rt_value_bool(0), "rt_compile_to_native_with_opt ok==false");
    CHECK(rt_string_len(rt_tuple_get(tup2, 1)) > 0, "rt_compile_to_native_with_opt msg non-empty");
#endif

    if (failures > 0) {
        fprintf(stderr, "FAIL rt_array_u8_index_checked_selfcheck: %d/%d failed\n", failures, checks);
        return 1;
    }
    printf("PASS rt_array_u8_index_checked_selfcheck: %d checks\n", checks);
    return 0;
}
#endif
