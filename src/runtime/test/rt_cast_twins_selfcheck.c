/* Selfcheck for C runtime cast/conversion twins:
 *   rt_any_cast_float_checked
 *   rt_any_unbox_float_checked
 *   rt_char_to_string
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
#include <sys/wait.h>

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

static void fail_nil_int(void) { (void)rt_any_cast_int_checked(rt_value_nil(), 64); }
static void fail_opt_int(void) { (void)rt_any_cast_int_checked(rt_enum_new(1, 0, rt_value_int(7)), 64); }
static void fail_str_f64(void) { (void)rt_any_cast_float_checked(rt_string_new((const uint8_t*)"q", 1), 64); }
static void fail_nil_f64(void) { (void)rt_any_cast_float_checked(rt_value_nil(), 64); }
static void fail_bool_unbox(void) { (void)rt_any_cast_float_checked(rt_value_bool(1), -64); }
static void fail_str_unbox(void) { (void)rt_any_cast_float_checked(rt_string_new((const uint8_t*)"q", 1), -64); }
static void fail_nil_unbox(void) { (void)rt_any_cast_float_checked(rt_value_nil(), -64); }

int main(void) {
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_int(7), 64)) == 7.0);
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_float(2.5), 64)) == 2.5);
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_bool(1), 64)) == 1.0);
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_bool(0), 64)) == 0.0);
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_u64(42), 32)) == 42.0);
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_int(7), -64)) == 7.0);
    assert(rt_value_as_float(rt_any_cast_float_checked(rt_value_float(3.25), -64)) == 3.25);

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

    assert(rt_any_cast_int_checked(sp_char, 64) == 'Z');
    assert(rt_any_cast_int_checked(rt_enum_new(999, 5, rt_value_nil()), 64) == 5);
    assert((uint64_t)rt_any_cast_int_checked(rt_value_float(12000000000000000000.0), -64) == 12000000000000000000ULL);

    assert(expect_exit_1(fail_nil_int));
    assert(expect_exit_1(fail_opt_int));
    assert(expect_exit_1(fail_str_f64));
    assert(expect_exit_1(fail_nil_f64));
    assert(expect_exit_1(fail_bool_unbox));
    assert(expect_exit_1(fail_str_unbox));
    assert(expect_exit_1(fail_nil_unbox));

    puts("PASS: rt_cast_twins_selfcheck");
    return 0;
}
#endif
