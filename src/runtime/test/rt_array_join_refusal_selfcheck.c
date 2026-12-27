#ifdef _WIN32
#include <stdio.h>
int main(void) { puts("SKIP: rt_array_join_refusal_selfcheck is POSIX-only (fork)"); return 77; }
#else
/* Lists that do not fit: rt_array_extend_i64 between [u8] and the word and
 * float layouts, and rt_array_concat_checked. A refused call stops the program
 * with 70, so each one runs in a child. Built and run by
 * scripts/check/check-runtime-misc-dedup-selfcheck.shs. */
#include "runtime.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern int8_t rt_array_extend_i64(int64_t dst, int64_t src, int64_t count);
extern int8_t rt_array_insert(int64_t array_value, int64_t index, int64_t value);

static unsigned checks;
#define CHECK(x) do { ++checks; if (!(x)) { fprintf(stderr, "FAIL line=%d check=%u\n", __LINE__, checks); return 1; } } while (0)
#define H(a) ((int64_t)(uintptr_t)(a))

static SplArray* watched;
static int64_t watched_len;
static void check_unchanged(void) {
    if (rt_array_len(watched) != watched_len) _exit(71);
}
/* Exit status of a child that runs the extend: 70 = refused with the
 * destination unchanged, 71 = refused after a change, 0 = accepted. */
static int extend_status(SplArray* dst, SplArray* src) {
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        fclose(stderr); /* the message is expected */
        watched = dst;
        watched_len = rt_array_len(dst);
        atexit(check_unchanged);
        rt_array_extend_i64(H(dst), H(src), -1);
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) != pid || !WIFEXITED(status)) return -1;
    return WEXITSTATUS(status);
}

static int extend_raw_status(SplArray* dst, int64_t src, int64_t count) {
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        fclose(stderr);
        watched = dst;
        watched_len = rt_array_len(dst);
        atexit(check_unchanged);
        rt_array_extend_i64(H(dst), src, count);
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) != pid || !WIFEXITED(status)) return -1;
    return WEXITSTATUS(status);
}

static int byte_store_status(SplArray* dst, int kind, int64_t val) {
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        fclose(stderr);
        watched = dst;
        watched_len = rt_array_len(dst);
        atexit(check_unchanged);
        if (kind == 0) rt_array_push(dst, val);
        else if (kind == 1) rt_array_set(dst, 0, val);
        else rt_array_insert(H(dst), 0, val);
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) != pid || !WIFEXITED(status)) return -1;
    return WEXITSTATUS(status);
}

static int concat_status(int64_t left, int64_t right, int64_t floats) {
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        fclose(stderr);
        rt_array_concat_checked((SplArray*)(uintptr_t)left, (SplArray*)(uintptr_t)right, floats);
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) != pid || !WIFEXITED(status)) return -1;
    return WEXITSTATUS(status);
}

int main(void) {
    SplArray* u = rt_array_new_with_cap_u64(3); /* [u64] */
    SplArray* r = rt_array_new_with_cap_u64(2); /* [u64] */
    SplArray* t = rt_array_new(2);              /* tagged integers */
    SplArray* b = rt_byte_array_new(2);         /* [u8] */
    SplArray* c = rt_byte_array_new(2);         /* [u8] */
    CHECK(u && r && t && b && c);
    CHECK(rt_array_push(u, 5) && rt_array_push(u, 0x10) && rt_array_push(u, (int64_t)0x0102030405060708LL));
    CHECK(rt_array_push(r, 5) && rt_array_push(r, 0x10));
    CHECK(rt_array_push(t, rt_value_int(5)) && rt_array_push(t, rt_value_int(0x10)));
    CHECK(rt_array_push(b, rt_value_int(0x10)) && rt_array_push(b, rt_value_int(0x78)));
    CHECK(rt_array_extend_i64(H(c), H(b), 2));

    /* [u64] and generic -> [u8]: the low byte of every integer. */
    SplArray* wide = rt_array_new(3);
    CHECK(wide);
    CHECK(rt_array_push(wide, rt_value_int(0x0102030405060708LL)));
    CHECK(rt_array_push(wide, rt_value_int(INT64_MAX - 1)));
    CHECK(rt_array_push(wide, rt_value_int(-1)));
    CHECK(rt_array_extend_i64(H(c), H(u), 3) && rt_array_extend_i64(H(c), H(wide), -1));
    const int64_t low[] = {0x10, 0x78, 5, 0x10, 8, 8, 0xfe, 0xff};
    CHECK(rt_array_len(c) == 8);
    for (int i = 0; i < 8; i++) CHECK(rt_array_get(c, i) == low[i]);

    /* What a packed list cannot hold stops the program with 70 and leaves the
     * list as it was; no elements to copy is never an error. */
    SplArray* floats = rt_array_new_with_cap_f64(1);
    SplArray* text = rt_array_new(2);
    SplArray* flags = rt_array_new(1);
    CHECK(floats && text && flags);
    CHECK(rt_typed_f64_push(floats, 2.5));
    CHECK(rt_array_push(text, rt_value_int(1)));
    CHECK(rt_array_push(text, rt_string_new((const uint8_t*)"x", 1)));
    CHECK(rt_array_push(flags, rt_value_bool(1)));
    SplArray* const refused[][2] = {{c, floats}, {c, text}, {c, flags}, {r, text}, {r, flags}, {r, floats}, {floats, b}, {floats, u}};
    for (size_t i = 0; i < sizeof refused / sizeof refused[0]; i++) {
        CHECK(rt_array_extend_i64(H(refused[i][0]), H(refused[i][1]), 0));
        CHECK(extend_status(refused[i][0], refused[i][1]) == 70);
    }

    /* concat_checked: an argument that is no array, or no float for a list of
     * floats, stops the program; anything else is what rt_array_concat gives. */
    SplArray* boxed = rt_array_new(1);
    SplArray* none = rt_array_new(0);
    CHECK(boxed && none);
    CHECK(rt_array_push(boxed, rt_value_float(1.5)));
    SplArray* joined = rt_array_concat_checked(boxed, floats, 1);
    CHECK(rt_array_len(joined) == 2 && rt_value_as_float(rt_array_get(joined, 1)) == 2.5);
    CHECK(rt_array_len(boxed) == 1);
    CHECK(rt_array_len(rt_array_concat_checked(floats, none, 1)) == 1);
    CHECK(rt_array_len(rt_array_concat_checked(none, t, 0)) == 2);
    CHECK(concat_status(H(floats), H(t), 0) == 70);
    CHECK(concat_status(H(boxed), H(t), 1) == 70);
    CHECK(concat_status(H(boxed), H(b), 1) == 70);
    CHECK(concat_status(H(boxed), H(u), 1) == 70);
    CHECK(concat_status(H(boxed), H(text), 1) == 70);
    CHECK(concat_status(H(t), rt_string_new((const uint8_t*)"ab", 2), 0) == 70);
    CHECK(concat_status(H(t), rt_value_int(5), 0) == 70);
    CHECK(concat_status(H(t), rt_value_nil(), 0) == 70);
    CHECK(concat_status(H(t), H(text), 0) == 0);

    /* extend with a non-array source traps with 70 even when count <= 0. */
    CHECK(extend_raw_status(t, rt_string_new((const uint8_t*)"ab", 2), -1) == 70);
    CHECK(extend_raw_status(t, rt_value_int(5), -1) == 70);
    CHECK(extend_raw_status(t, rt_value_nil(), 0) == 70);

    /* [u8] push/set/insert refuse non-integers with 70 and leave dst unchanged. */
    int64_t non_ints[] = {
        rt_value_nil(),
        rt_value_float(2.5),
        rt_value_bool(1),
        rt_string_new((const uint8_t*)"x", 1)
    };
    for (size_t i = 0; i < sizeof non_ints / sizeof non_ints[0]; i++) {
        for (int op = 0; op < 3; op++) {
            CHECK(byte_store_status(b, op, non_ints[i]) == 70);
        }
    }

    printf("PASS rt_array_join_refusal checks=%u refused=8 concat_checked=1 extend_nonarray=3 byte_store_refused=12\n", checks);
    return 0;
}
#endif
