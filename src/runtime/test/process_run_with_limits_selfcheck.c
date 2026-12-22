/*
 * Standalone self-check for the core-C rt_process_run_with_limits and
 * rt_process_run_with_limits_tuple owners in src/runtime/.
 *
 * POSIX: links against the core-C bootstrap runtime libsimple_runtime.a and
 * verifies basic capture, RLIMIT_NOFILE enforcement, timeout termination,
 * empty-command rejection, and the raw 3-word tuple facade.
 *
 * Windows: verifies fail-closed refusal when any resource limit is requested.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "runtime.h"

static void check_str(const char* label, int64_t value, const char* expected) {
    uint64_t len = rt_string_len(value);
    const char* data = (const char*)rt_string_data(value);
    size_t want_len = strlen(expected);
    if (len != (uint64_t)want_len || (want_len > 0 && (!data || memcmp(data, expected, want_len) != 0))) {
        fprintf(stderr, "FAIL %s: got len=%llu '%.*s', want '%s'\n",
                label, (unsigned long long)len, (int)len, data ? data : "", expected);
        exit(1);
    }
}

static void check_contains(const char* label, int64_t value, const char* needle) {
    uint64_t len = rt_string_len(value);
    const char* data = (const char*)rt_string_data(value);
    char buf[512];
    size_t copy = len < (uint64_t)(sizeof(buf) - 1) ? (size_t)len : sizeof(buf) - 1;
    if (copy > 0 && data) {
        memcpy(buf, data, copy);
    }
    buf[copy] = '\0';
    if (!strstr(buf, needle)) {
        fprintf(stderr, "FAIL %s: got '%s', want substring '%s'\n", label, buf, needle);
        exit(1);
    }
}

static SplArray* make_pair_args(const char* a0, const char* a1) {
    SplArray* arr = rt_array_new(2);
    rt_array_push(arr, rt_string_new((const uint8_t*)a0, (uint64_t)strlen(a0)));
    rt_array_push(arr, rt_string_new((const uint8_t*)a1, (uint64_t)strlen(a1)));
    return arr;
}

int main(void) {
#ifdef _WIN32
    SplArray* res = rt_process_run_with_limits("cmd", 3, NULL, 1000, 1024 * 1024, 0, 0, 0);
    check_contains("win.unsupported", rt_array_get(res, 1), "not supported on this host");
    if (rt_value_as_int(rt_array_get(res, 2)) != -1) {
        fprintf(stderr, "FAIL win.code=%lld\n", (long long)rt_value_as_int(rt_array_get(res, 2)));
        return 1;
    }
    puts("CORE_C_PROCESS_RUN_WITH_LIMITS: WIN32 FAIL-CLOSED PASS (1/1)");
    return 0;
#else
    const char* sh = "/bin/sh";

    /* 1. Basic stdout/stderr/exit capture via SplArray owner */
    {
        SplArray* args = make_pair_args("-c", "echo hi");
        SplArray* res = rt_process_run_with_limits(sh, 7, args, 10000, 0, 0, 0, 0);
        check_str("echo.out", rt_array_get(res, 0), "hi\n");
        check_str("echo.err", rt_array_get(res, 1), "");
        if (rt_value_as_int(rt_array_get(res, 2)) != 0) {
            fprintf(stderr, "FAIL echo.code=%lld\n", (long long)rt_value_as_int(rt_array_get(res, 2)));
            return 1;
        }
        puts("PASS 1/5 echo_array");
    }

    /* 2. RLIMIT_NOFILE enforced by child process */
    {
        SplArray* args = make_pair_args("-c", "ulimit -n");
        SplArray* res = rt_process_run_with_limits(sh, 7, args, 10000, 0, 0, 64, 0);
        check_str("nofile.out", rt_array_get(res, 0), "64\n");
        if (rt_value_as_int(rt_array_get(res, 2)) != 0) {
            fprintf(stderr, "FAIL nofile.code=%lld\n", (long long)rt_value_as_int(rt_array_get(res, 2)));
            return 1;
        }
        puts("PASS 2/5 rlimit_nofile_64_array");
    }

    /* 3. Timeout kills child and reports capture timeout with status -1 */
    {
        SplArray* args = make_pair_args("-c", "sleep 5");
        SplArray* res = rt_process_run_with_limits(sh, 7, args, 150, 0, 0, 0, 0);
        check_contains("timeout.err", rt_array_get(res, 1), "timeout reached");
        if (rt_value_as_int(rt_array_get(res, 2)) != -1) {
            fprintf(stderr, "FAIL timeout.code=%lld\n", (long long)rt_value_as_int(rt_array_get(res, 2)));
            return 1;
        }
        puts("PASS 3/5 timeout_array");
    }

    /* 4. Empty command is rejected without spawning */
    {
        SplArray* res = rt_process_run_with_limits("", 0, NULL, 1000, 0, 0, 0, 0);
        check_contains("invalid.err", rt_array_get(res, 1), "invalid command");
        if (rt_value_as_int(rt_array_get(res, 2)) != -1) {
            fprintf(stderr, "FAIL invalid.code=%lld\n", (long long)rt_value_as_int(rt_array_get(res, 2)));
            return 1;
        }
        puts("PASS 4/5 invalid_command_array");
    }

    /* 5. Raw 3-word tuple facade matches array owner and applies max_fds=64 */
    {
        SplArray* args = make_pair_args("-c", "ulimit -n");
        int64_t* tup = rt_process_run_with_limits_tuple(sh, 7, args, 10000, 0, 0, 64, 0);
        if (!tup) {
            fprintf(stderr, "FAIL tuple null\n");
            return 1;
        }
        check_str("tuple.out", tup[0], "64\n");
        check_str("tuple.err", tup[1], "");
        if (tup[2] != 0) {
            fprintf(stderr, "FAIL tuple.code=%lld\n", (long long)tup[2]);
            return 1;
        }
        puts("PASS 5/5 rlimit_nofile_64_tuple");
    }

    puts("CORE_C_PROCESS_RUN_WITH_LIMITS: ALL PASS (5/5)");
    return 0;
#endif
}
