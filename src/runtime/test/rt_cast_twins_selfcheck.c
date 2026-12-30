/* Selfcheck for C runtime cast/conversion twins:
 *   rt_any_cast_float_checked
 *   rt_char_to_string
 *   rt_any_cast_int (strict text contract, non-text passthrough)
 *   rt_any_cast_int_checked (nil, Option, char, enum, large float->u64)
 */
#if defined(_WIN32)
#include <stdio.h>
int main(void) {
    puts("SKIP: rt_cast_twins_selfcheck is POSIX-only");
    return 77;
}
#else
#include "../runtime_native.c"
#include <assert.h>
#include <errno.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

void spl_panic(const char* msg) {
    fprintf(stderr, "PANIC: %s\n", msg ? msg : "");
    _exit(101);
}

static int expect_exit_1(void (*fn)(void)) {
    pid_t pid = fork();
    if (pid == 0) {
        fn();
        _exit(0);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    return WIFEXITED(status) && WEXITSTATUS(status) == 1;
}

static int expect_exit_1_stderr(void (*fn)(void), const char* want) {
    int fds[2];
    if (pipe(fds) != 0) return 0;
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) {
        close(fds[0]);
        close(fds[1]);
        return 0;
    }
    if (pid == 0) {
        close(fds[0]);
        if (dup2(fds[1], STDERR_FILENO) < 0) _exit(98);
        close(fds[1]);
        fn();
        _exit(0);
    }
    close(fds[1]);
    char buf[256];
    size_t used = 0;
    for (;;) {
        ssize_t n = read(fds[0], buf + used, sizeof(buf) - 1 - used);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        used += (size_t)n;
        if (used >= sizeof(buf) - 1) break;
    }
    buf[used] = '\0';
    close(fds[0]);
    int status = 0;
    waitpid(pid, &status, 0);
    return WIFEXITED(status) && WEXITSTATUS(status) == 1 && strcmp(buf, want) == 0;
}

static void fail_nil_int(void) { (void)rt_any_cast_int_checked(rt_value_nil(), 64); }
static void fail_opt_int(void) { (void)rt_any_cast_int_checked(rt_enum_new(1, 0, rt_value_int(7)), 64); }
static void fail_str_f64(void) { (void)rt_any_cast_float_checked(rt_string_new((const uint8_t*)"q", 1), 64); }
static void fail_nil_f64(void) { (void)rt_any_cast_float_checked(rt_value_nil(), 64); }
static void fail_bool_unbox(void) { (void)rt_any_cast_float_checked(rt_value_bool(1), -64); }
static void fail_str_unbox(void) { (void)rt_any_cast_float_checked(rt_string_new((const uint8_t*)"q", 1), -64); }
static void fail_nil_unbox(void) { (void)rt_any_cast_float_checked(rt_value_nil(), -64); }
static void fail_cast_empty_int(void) { (void)rt_any_cast_int(rt_string_new((const uint8_t*)"", 0)); }
static void fail_cast_digits_int(void) { (void)rt_any_cast_int(rt_string_new((const uint8_t*)"123", 3)); }
static void fail_cast_multi_int(void) { (void)rt_any_cast_int(rt_string_new((const uint8_t*)"ab", 2)); }
static void fail_cast_bad_utf8_int(void) { (void)rt_any_cast_int(rt_string_new((const uint8_t*)"\xc3", 1)); }
static void fail_cast_empty_i32(void) { (void)rt_any_cast_int_checked(rt_string_new((const uint8_t*)"", 0), 32); }
static void fail_cast_multi_u8(void) { (void)rt_any_cast_int_checked(rt_string_new((const uint8_t*)"ab", 2), -8); }
static void fail_cast_nil_i32(void) { (void)rt_any_cast_int_checked(rt_value_nil(), 32); }
static void fail_cast_nil_u8(void) { (void)rt_any_cast_int_checked(rt_value_nil(), -8); }

int main(void) {
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_int(7), 64)) == 7.0);
    int64_t f_box_64 = rt_value_float(2.5);
    assert(rt_any_cast_float_checked(f_box_64, 64) == f_box_64);
    assert(rt_value_as_float(f_box_64) == 2.5);
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_bool(1), 64)) == 1.0);
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_bool(0), 64)) == 0.0);
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_u64(42), 32)) == 42.0);
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_int(7), -64)) == 7.0);
    int64_t f_box_unbox = rt_value_float(3.25);
    assert(rt_any_cast_float_checked(f_box_unbox, -64) == f_box_unbox);
    assert(rt_value_as_float(f_box_unbox) == 3.25);

    int64_t e_src = rt_string_new((const uint8_t*)"\xc3\xa9", 2);
    int64_t e_copy = rt_char_to_string(e_src);
    assert(e_copy != e_src);
    assert(rt_string_len(e_copy) == 2);
    rt_string_free(e_copy);
    assert(rt_string_len(e_src) == 2);
    assert(rt_char_to_string(rt_value_nil()) == rt_value_nil());

    int64_t sp_char = (int64_t)((((1ULL << 40) | (uint64_t)'Z') << 3) | 3ULL);
    int64_t z_str = rt_char_to_string(sp_char);
    assert(rt_string_len(z_str) == 1 && rt_string_data(z_str)[0] == 'Z');
    int64_t b_str = rt_char_to_string(66);
    assert(rt_string_len(b_str) == 1 && rt_string_data(b_str)[0] == 'B');

    assert(rt_any_cast_int(rt_string_new((const uint8_t*)"6", 1)) == 54);
    assert(rt_any_cast_int(e_src) == 233);
    assert(rt_any_cast_int(rt_string_new((const uint8_t*)"\xf0\x9f\x98\x80", 4)) == 128512);
    assert(rt_any_cast_int(rt_value_int(-7)) == -7);
    assert(rt_any_cast_int(rt_value_bool(1)) == 1);
    assert(rt_any_cast_int(rt_value_float(2.9)) == 2);

    assert(rt_any_cast_int_checked(sp_char, 64) == 'Z');
    assert(rt_any_cast_int_checked(rt_string_new((const uint8_t*)"A", 1), 32) == 65);
    assert(rt_any_cast_int_checked(rt_string_new((const uint8_t*)"B", 1), -8) == 66);
    assert(rt_any_cast_int_checked(rt_enum_new(999, 5, rt_value_nil()), 64) == 5);
    assert((uint64_t)rt_any_cast_int_checked(rt_value_float(12000000000000000000.0), -64) == 12000000000000000000ULL);

    assert(expect_exit_1(fail_nil_int));
    assert(expect_exit_1(fail_opt_int));
    assert(expect_exit_1(fail_str_f64));
    assert(expect_exit_1(fail_nil_f64));
    assert(expect_exit_1(fail_bool_unbox));
    assert(expect_exit_1(fail_str_unbox));
    assert(expect_exit_1(fail_nil_unbox));
    const char* want_str_i64 = "error: semantic: type mismatch: cannot cast str to i64\n";
    assert(expect_exit_1_stderr(fail_cast_empty_int, want_str_i64));
    assert(expect_exit_1_stderr(fail_cast_digits_int, want_str_i64));
    assert(expect_exit_1_stderr(fail_cast_multi_int, want_str_i64));
    assert(expect_exit_1_stderr(fail_cast_bad_utf8_int, want_str_i64));
    assert(expect_exit_1_stderr(fail_cast_empty_i32, "error: semantic: type mismatch: cannot cast str to i32\n"));
    assert(expect_exit_1_stderr(fail_cast_multi_u8, "error: semantic: type mismatch: cannot cast str to u8\n"));
    assert(expect_exit_1_stderr(fail_cast_nil_i32, "error: semantic: type mismatch: cannot cast nil to i32\n"));
    assert(expect_exit_1_stderr(fail_cast_nil_u8, "error: semantic: type mismatch: cannot cast nil to u8\n"));

    puts("PASS: rt_cast_twins_selfcheck");
    return 0;
}
#endif
