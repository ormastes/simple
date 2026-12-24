/* Packed-array and wide-integer hardening for the core-C runtime, one block
 * per defect (all pre-existing, found while fixing native gzip):
 *
 *   1. rt_string_join / rt_array_join_any read every element as an 8-byte
 *      slot, so a [u8] (BYTES) array was read past its buffer, and integer
 *      elements rendered as "" (Rust renders them with rt_value_to_string).
 *   2. rt_index_set / rt_push stored a TAGGED value verbatim into a
 *      U64_PACKED array (56 became 448); the read side hands out raw words.
 *   4. rt_native_eq had no heap wide-int arm, the dict hashed wide boxes by
 *      pointer, and rt_sort_cmp ranked wide boxes Equal (so max/sort of
 *      words >= 2^60 was wrong).
 *
 * Every expected value is pinned numerically against the raw slot contents
 * (byte for byte, word for word), so a byte-order dependent read or write
 * would fail here on a big-endian host too.
 * Bug: doc/08_tracking/bug/runtime_array_hardening_2026-10-19.md
 * Build: cc -std=gnu11 -ffunction-sections -fdata-sections -I src/runtime \
 *   src/runtime/test/rt_array_hardening_selfcheck.c src/runtime/runtime_native.c \
 *   -Wl,--gc-sections -lm -pthread -ldl */
#include "runtime.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int64_t rt_array_join_any(int64_t array, int64_t separator);
extern int64_t rt_array_max(int64_t receiver);

/* runtime.c owns spl_panic; this selfcheck links runtime_native.c alone.
 * Under the c-runtime test kind (SIMPLE_TEST_CORE_RUNTIME) the core-C owner
 * runtime_legacy_core.c defines it instead. */
#ifndef SIMPLE_TEST_CORE_RUNTIME
/* Same report and status as runtime.c's spl_panic. */
void spl_panic(const char* msg) {
    fprintf(stderr, "PANIC: %s\n", msg ? msg : "unknown error");
    exit(1);
}
#endif

static unsigned checks;
#define CHECK(x) do { ++checks; if (!(x)) { fprintf(stderr, "FAIL line=%d check=%u\n", __LINE__, checks); return 1; } } while (0)

static int text_is(int64_t s, const char* want) {
    size_t n = strlen(want);
    return rt_string_len(s) == (int64_t)n && (n == 0 || memcmp(rt_string_data(s), want, n) == 0);
}

static int64_t rv(SplArray* a) { return (int64_t)(uintptr_t)a; }

#ifndef _WIN32
#include <sys/wait.h>
#include <unistd.h>
/* Run one typed word write on a BYTES array in a child; it must exit 1 with
 * the spl_panic report. runtime.c prints "PANIC: ", runtime_legacy_core.c
 * "panic: "; the message after the prefix is the cross-lane contract (the
 * Rust runtime prints the runtime.c line). */
static int word_write_traps(SplArray* bytes, int op) {
    int fds[2];
    if (pipe(fds) != 0) return 0;
    pid_t pid = fork();
    if (pid < 0) return 0;
    if (pid == 0) {
        close(fds[0]);
        dup2(fds[1], 2);
        switch (op) {
        case 0: rt_typed_words_i64_set(bytes, 0, 1); break;
        case 1: rt_typed_words_u64_set(bytes, 0, 1); break;
        case 2: rt_typed_words_u32_set(bytes, 0, 1); break;
        case 3: rt_typed_words_i64_push(bytes, 1); break;
        case 4: rt_typed_words_u64_push(bytes, 1); break;
        default: rt_typed_words_u32_push(bytes, 1); break;
        }
        _exit(0);
    }
    close(fds[1]);
    char err[512];
    size_t got = 0;
    ssize_t n;
    while (got < sizeof err - 1 && (n = read(fds[0], err + got, sizeof err - 1 - got)) > 0) got += (size_t)n;
    err[got] = 0;
    close(fds[0]);
    int status = 0;
    if (waitpid(pid, &status, 0) != pid) return 0;
    return WIFEXITED(status) && WEXITSTATUS(status) == 1 &&
           strstr(err, ": typed word write: a [u8] array cannot be written through a "
                       "word-typed array parameter ([i64]/[u64]/[u32])\n") != NULL;
}
#endif

int main(void) {
    const int64_t big = (int64_t)((1ULL << 60) + 5);
    const int64_t bigger = (int64_t)(1ULL << 61);
    int64_t comma = rt_string_new((const uint8_t*)",", 1);

    /* ---- 1. join over packed layouts and integer elements ---------------- */
    SplArray* bytes = rt_byte_array_new(3);
    CHECK(bytes);
    for (int i = 0; i < 3; i++) CHECK(rt_typed_bytes_u8_push(bytes, 65 + i));
    CHECK(text_is(rt_string_join(rv(bytes), comma), "65,66,67"));
    CHECK(text_is(rt_array_join_any(rv(bytes), comma), "65,66,67"));
    SplArray* words = rt_array_new_with_cap_u64(2);
    CHECK(words);
    CHECK(rt_typed_words_u64_push(words, 65));
    CHECK(rt_typed_words_u64_push(words, big));
    CHECK(text_is(rt_string_join(rv(words), comma), "65,1152921504606846981"));
    CHECK(text_is(rt_array_join_any(rv(words), comma), "65,1152921504606846981"));
    SplArray* ints = rt_array_new(3);
    CHECK(rt_array_push(ints, rt_value_int(1)));
    CHECK(rt_array_push(ints, rt_string_new((const uint8_t*)"x", 1)));
    CHECK(rt_array_push(ints, rt_value_int(10000)));
    CHECK(text_is(rt_string_join(rv(ints), comma), "1,x,10000"));

    /* ---- 2. RuntimeValue writes into packed arrays store the raw element --
     * rt_index_set / rt_push are the entry points compiled code hands a
     * RuntimeValue (`data[i] = v`, `data.push(v)` on an untyped receiver). */
    SplArray* w = rt_array_new_with_cap_u64(4);
    CHECK(w);
    CHECK(rt_typed_words_u64_push(w, 1));
    CHECK(rt_typed_words_u64_push(w, 2));
    CHECK(rt_index_set(rv(w), rt_value_int(0), rt_value_int(56)));
    CHECK(rt_push(rv(w), rt_value_int(9)) == rv(w));
    CHECK(rt_push(rv(w), rt_value_int(big)) == rv(w));          /* wide box */
    CHECK(rt_push(rv(w), rt_value_u64((int64_t)-1)) == rv(w));  /* u64 box */
    CHECK(rt_index_set(rv(w), rt_value_int(-4), rt_value_int(8)));
    /* a position in a u64 box (an untyped receiver) is a position too */
    CHECK(rt_index_set(rv(w), rt_value_u64(2), rt_value_int(77)));
    CHECK(rt_index_get(rv(w), rt_value_u64(2)) == rt_value_int(77));
    CHECK(rt_index_set(rv(w), rt_value_u64(2), rt_value_int(9)));
    CHECK(!rt_index_set(rv(w), rt_value_u64(5), rt_value_int(1)));
    CHECK(!rt_index_set(rv(w), rt_value_u64((int64_t)-1), rt_value_int(1)));
    CHECK(rt_index_get(rt_string_new((const uint8_t*)"xyz", 3), rt_value_u64(1)) ==
          rt_index_get(rt_string_new((const uint8_t*)"xyz", 3), rt_value_int(1)));
    const uint64_t want_words[] = {56, 8, 9, (uint64_t)big, UINT64_MAX};
    CHECK(rt_array_len(w) == 5);
    for (int i = 0; i < 5; i++) CHECK(rt_typed_words_u64_at(w, i) == (int64_t)want_words[i]);
    /* rt_array_set / rt_array_push keep the C lane's raw-word contract */
    CHECK(rt_array_set(w, 0, 40) && rt_typed_words_u64_at(w, 0) == 40);
    CHECK(rt_index_set(rv(bytes), rt_value_int(0), rt_value_int(56)));
    CHECK(rt_push(rv(bytes), rt_value_u64(200)) == rv(bytes));
    CHECK(rt_array_len(bytes) == 4);
    const uint8_t want_bytes[] = {56, 66, 67, 200};
    for (int i = 0; i < 4; i++) CHECK(rt_bytes_u8_at(bytes, i) == want_bytes[i]);

    /* ---- 3. typed word readers on a BYTES array read the byte ------------
     * A [u8] reaching a [i64]/[u64]/[u32] parameter through an untyped caller
     * was read as 8-byte slots of the byte buffer. Readers (including the
     * hoisted raw_data_at, whose pointer has bit 0 set for BYTES) decode the
     * byte; a typed word write into a BYTES array is a runtime error.
     * Bug: seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27 */
    for (int i = 0; i < 4; i++) {
        CHECK(rt_typed_words_i64_at(bytes, i) == want_bytes[i]);
        CHECK(rt_typed_words_u64_at(bytes, i) == want_bytes[i]);
        CHECK(rt_typed_words_u32_at(bytes, i) == want_bytes[i]);
    }
    CHECK(rt_typed_words_i64_at(bytes, -1) == 200);
    CHECK(rt_typed_words_i64_at(bytes, 4) == 0);
    int64_t tagged = rt_array_data_ptr(bytes) | 1;
    for (int i = 0; i < 4; i++) CHECK(rt_typed_words_u64_raw_data_at(tagged, i) == want_bytes[i]);
#ifndef _WIN32
    for (int op = 0; op < 6; op++) CHECK(word_write_traps(bytes, op));
    CHECK(rt_array_len(bytes) == 4 && rt_bytes_u8_at(bytes, 0) == 56 && rt_bytes_u8_at(bytes, 1) == 66);
#endif

    /* ---- 4. wide integers compare, hash and order by value --------------- */
    int64_t a = rt_value_int(big), b = rt_value_int(big);
    CHECK(a != b);                               /* two distinct boxes */
    CHECK(rt_native_eq(a, b) == 1);
    CHECK(rt_native_eq(a, rt_value_int(bigger)) == 0);
    CHECK(rt_native_eq(a, rt_value_u64(big)) == 1);   /* u64 box, same value */
    CHECK(rt_native_eq(rt_value_u64(big), a) == 1);
    CHECK(rt_native_eq(rt_value_int(-big), rt_value_u64(-big)) == 0);
    CHECK(rt_native_eq(a, rt_value_int(5)) == 0);
    int64_t d = rt_dict_new(4);
    CHECK(rt_dict_set(d, a, rt_value_int(1)));
    CHECK(rt_dict_contains(d, b));
    CHECK(rt_dict_get(d, b) == rt_value_int(1));
    CHECK(rt_dict_contains(d, rt_value_u64(big)));
    CHECK(!rt_dict_contains(d, rt_value_int(bigger)));

    SplArray* g = rt_array_new(4);          /* generic array of tagged/wide */
    CHECK(rt_array_push(g, rt_value_int(bigger)));
    CHECK(rt_array_push(g, rt_value_int(5)));
    CHECK(rt_array_push(g, a));
    CHECK(rt_array_push(g, rt_value_int(-bigger)));
    CHECK(rt_native_eq(rt_array_max(rv(g)), rt_value_int(bigger)));
    CHECK(rt_sort(rv(g)) == rv(g));
    const int64_t sorted_g[] = {-bigger, 5, big, bigger};
    for (int i = 0; i < 4; i++) CHECK(rt_native_eq(rt_array_get(g, i), rt_value_int(sorted_g[i])));

    SplArray* p = rt_array_new_with_cap_u64(3);   /* packed [u64] max */
    CHECK(rt_typed_words_u64_push(p, big));
    CHECK(rt_typed_words_u64_push(p, bigger));
    CHECK(rt_typed_words_u64_push(p, 5));
    CHECK(rt_native_eq(rt_array_max(rv(p)), rt_value_int(bigger)));
    CHECK(rt_typed_words_u64_push(p, (int64_t)-1));     /* u64::MAX is the max */
    CHECK(rt_value_as_u64(rt_array_max(rv(p))) == (int64_t)-1);

    printf("PASS rt_array_hardening: %u checks\n", checks);
    return 0;
}
