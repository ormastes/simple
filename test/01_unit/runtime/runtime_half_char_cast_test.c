/* Probe for c_runtime_half_character_cast_gives_first_byte_2026-12-25.
 * Verifies rt_any_cast_int_checked rejects ill-formed UTF-8 byte sequences
 * (lone lead byte 0xC3, lone continuation 0x80, truncated 3-byte 0xE2 0x82,
 * overlong 0xC0 0xAF) with exit(1) and the semantic type error, while
 * returning exact Unicode scalar code points for valid 1-char UTF-8 strings. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern int64_t rt_string_new(const uint8_t* data, uint64_t len);
extern int64_t rt_any_cast_int_checked(int64_t value, int64_t target);

static int expect_reject(const char* label, const uint8_t* bytes, uint64_t len, int64_t target, const char* want_err) {
    int pipefd[2];
    if (pipe(pipefd) != 0) return 0;
    fflush(stdout);
    pid_t pid = fork();
    if (pid < 0) return 0;
    if (pid == 0) {
        close(pipefd[0]);
        dup2(pipefd[1], STDERR_FILENO);
        close(pipefd[1]);
        int64_t s = rt_string_new(bytes, len);
        int64_t v = rt_any_cast_int_checked(s, target);
        fprintf(stderr, "UNEXPECTED_RETURN=%lld\n", (long long)v);
        _exit(0);
    }
    close(pipefd[1]);
    char buf[512];
    ssize_t n = read(pipefd[0], buf, sizeof(buf) - 1);
    close(pipefd[0]);
    if (n < 0) n = 0;
    buf[n] = '\0';
    int status = 0;
    waitpid(pid, &status, 0);
    int exited_one = WIFEXITED(status) && WEXITSTATUS(status) == 1;
    int has_msg = strstr(buf, want_err) != NULL;
    if (!exited_one || !has_msg) {
        printf("FAIL %s: status=%d stderr=%s\n", label, status, buf);
        return 0;
    }
    printf("OK reject %s\n", label);
    return 1;
}

static int expect_accept(const char* label, const uint8_t* bytes, uint64_t len, int64_t want) {
    int64_t s = rt_string_new(bytes, len);
    int64_t got = rt_any_cast_int_checked(s, 64);
    if (got != want) {
        printf("FAIL %s: got=%lld want=%lld\n", label, (long long)got, (long long)want);
        return 0;
    }
    printf("OK accept %s -> %lld\n", label, (long long)got);
    return 1;
}

int main(void) {
    int ok = 1;
    const uint8_t lone_c3[] = { 0xC3 };
    const uint8_t lone_80[] = { 0x80 };
    const uint8_t trunc_3b[] = { 0xE2, 0x82 };
    const uint8_t overlong[] = { 0xC0, 0xAF };
    const uint8_t empty[] = { 0 };
    const uint8_t two_ascii[] = { 'a', 'b' };

    ok &= expect_reject("lone_0xC3_i64", lone_c3, 1, 64, "cannot cast str to i64");
    ok &= expect_reject("lone_0xC3_u8", lone_c3, 1, -8, "cannot cast str to u8");
    ok &= expect_reject("lone_0x80", lone_80, 1, 64, "cannot cast str to i64");
    ok &= expect_reject("trunc_3byte", trunc_3b, 2, 64, "cannot cast str to i64");
    ok &= expect_reject("overlong_2byte", overlong, 2, 64, "cannot cast str to i64");
    ok &= expect_reject("empty_str", empty, 0, 64, "cannot cast str to i64");
    ok &= expect_reject("two_chars", two_ascii, 2, 64, "cannot cast str to i64");

    const uint8_t ascii_a[] = { 'A' };
    const uint8_t e_acute[] = { 0xC3, 0xA9 };              /* U+00E9 = 233 */
    const uint8_t hangul_han[] = { 0xED, 0x95, 0x9C };     /* U+D55C = 54620 */
    const uint8_t rocket[] = { 0xF0, 0x9F, 0x9A, 0x80 };   /* U+1F680 = 128640 */

    ok &= expect_accept("ascii_A", ascii_a, 1, 65);
    ok &= expect_accept("utf8_2byte_e_acute", e_acute, 2, 233);
    ok &= expect_accept("utf8_3byte_hangul", hangul_han, 3, 54620);
    ok &= expect_accept("utf8_4byte_rocket", rocket, 4, 128640);

    puts(ok ? "ok" : "bad");
    return ok ? 0 : 1;
}
