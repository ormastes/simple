/* Focused POSIX/Linux selfcheck for _SIMPLE_STACK_SET stripping in
 * src/runtime/runtime_process_owned.c (sync bounded + async V2/V3 paths).
 *
 * Build and run on Linux/POSIX (clang):
 *   clang -std=c11 -O2 -Wall -Wextra -pthread -DRT_PROCESS_OWNED_CORE_ONLY \
 *       -ffunction-sections -fdata-sections -Wl,--gc-sections \
 *       -I src/runtime -I src/runtime/include \
 *       -o /tmp/rt_process_owned_stack_marker_selfcheck \
 *       src/runtime/test/rt_process_owned_stack_marker_selfcheck.c \
 *       src/runtime/runtime_process_owned.c \
 *       src/runtime/runtime_process_tree.c
 *   /tmp/rt_process_owned_stack_marker_selfcheck
 */
#if defined(__linux__) || defined(__APPLE__)

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include "runtime.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#ifdef __APPLE__
#include <crt_externs.h>
#endif

static int failures = 0;
static int checks = 0;

static char** current_environ(void) {
#ifdef __APPLE__
    return *_NSGetEnviron();
#else
    extern char** environ;
    return environ;
#endif
}

static int has_env_key_raw(const char* name) {
    char** envp = current_environ();
    size_t len = strlen(name);
    for (size_t i = 0; envp && envp[i]; i++) {
        if (strncmp(envp[i], name, len) == 0 && envp[i][len] == '=')
            return 1;
    }
    return 0;
}

static void check(const char* name, int cond, const char* detail) {
    checks++;
    if (cond) {
        printf("  ok   %s\n", name);
    } else {
        printf("  FAIL %s (%s)\n", name, detail ? detail : "failed");
        failures++;
    }
}

static int child_mode(void) {
    /* Inspect raw environ so even an explicitly empty `_SIMPLE_STACK_SET=`
     * entry is caught. */
    if (has_env_key_raw("_SIMPLE_STACK_SET")) {
        fprintf(stderr, "child inherited _SIMPLE_STACK_SET\n");
        return 91;
    }
    const char* keep = getenv("SIMPLE_TEST_KEEP");
    if (!keep || strcmp(keep, "yes") != 0) {
        fprintf(stderr, "child missing control var SIMPLE_TEST_KEEP=yes\n");
        return 92;
    }
    const char* extra = getenv("_SIMPLE_STACK_SET_EXTRA");
    if (!extra || strcmp(extra, "keep") != 0) {
        fprintf(stderr, "child missing prefix-collision var _SIMPLE_STACK_SET_EXTRA=keep\n");
        return 93;
    }
    printf("STACK_ENV_CLEAN\n");
    fflush(stdout);
    return 0;
}

static int64_t now_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    return (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

static void run_sync_probe(const char* self, const char* label, const char* marker_val) {
    char saved_val[256];
    int had_marker = 0;
    const char* prev = getenv("_SIMPLE_STACK_SET");
    if (prev) {
        had_marker = 1;
        snprintf(saved_val, sizeof(saved_val), "%s", prev);
    }
    int seeded = setenv("_SIMPLE_STACK_SET", marker_val, 1) == 0 &&
                 setenv("SIMPLE_TEST_KEEP", "yes", 1) == 0 &&
                 setenv("_SIMPLE_STACK_SET_EXTRA", "keep", 1) == 0;
    int parent_before = has_env_key_raw("_SIMPLE_STACK_SET");

    char out[4096], err[4096];
    memset(out, 0, sizeof(out));
    memset(err, 0, sizeof(err));
    RtOwnedProcessReceipt r;
    memset(&r, 0, sizeof(r));
    const char* argv[] = {self, "--child", NULL};
    bool ok = rt_process_run_owned_bounded(self, argv, 15000, sizeof(out) - 1,
                                           out, sizeof(out), err, sizeof(err), &r);

    const char* after = getenv("_SIMPLE_STACK_SET");
    int parent_after = has_env_key_raw("_SIMPLE_STACK_SET") &&
                       after != NULL && strcmp(after, marker_val) == 0;

    if (had_marker) setenv("_SIMPLE_STACK_SET", saved_val, 1);
    else unsetenv("_SIMPLE_STACK_SET");
    unsetenv("SIMPLE_TEST_KEEP");
    unsetenv("_SIMPLE_STACK_SET_EXTRA");

    check(label,
          seeded && parent_before == 1 && parent_after == 1 &&
          ok && r.runtime_error == 0 && r.exit_code == 0 &&
          strstr(out, "STACK_ENV_CLEAN") != NULL,
          err[0] ? err : "bounded child inherited _SIMPLE_STACK_SET or lost SIMPLE_TEST_KEEP");
}

static void run_async_probe(const char* self, const char* label,
                            const char* marker_val, int use_v3) {
    char saved_val[256];
    int had_marker = 0;
    const char* prev = getenv("_SIMPLE_STACK_SET");
    if (prev) {
        had_marker = 1;
        snprintf(saved_val, sizeof(saved_val), "%s", prev);
    }
    int seeded = setenv("_SIMPLE_STACK_SET", marker_val, 1) == 0 &&
                 setenv("SIMPLE_TEST_KEEP", "yes", 1) == 0 &&
                 setenv("_SIMPLE_STACK_SET_EXTRA", "keep", 1) == 0;
    int parent_before = has_env_key_raw("_SIMPLE_STACK_SET");

    const char* argv[] = {self, "--child", NULL};
    RtOwnedProcessTokenV2 tok;
    RtOwnedProcessStartReceiptV2 srec;
    memset(&tok, 0, sizeof(tok));
    memset(&srec, 0, sizeof(srec));
    bool started = use_v3
        ? rt_process_owned_start_v3(self, argv, NULL, 0, 15000, 200, 4096, &tok, &srec)
        : rt_process_owned_start_v2(self, argv, 15000, 200, 4096, &tok, &srec);

    char out[4096], err[4096];
    size_t out_len = 0, err_len = 0;
    memset(out, 0, sizeof(out));
    memset(err, 0, sizeof(err));
    int terminal = 0;
    if (started && srec.accepted) {
        int64_t deadline = now_ms() + 15000;
        while (now_ms() < deadline) {
            RtOwnedProcessPollReceiptV2 poll;
            memset(&poll, 0, sizeof(poll));
            char chunk_o[1024], chunk_e[1024];
            if (!rt_process_owned_poll_v2(tok, 50, chunk_o, sizeof(chunk_o),
                                          chunk_e, sizeof(chunk_e), &poll))
                break;
            if (poll.stdout_bytes_delivered > 0 &&
                out_len + poll.stdout_bytes_delivered < sizeof(out)) {
                memcpy(out + out_len, chunk_o, (size_t)poll.stdout_bytes_delivered);
                out_len += (size_t)poll.stdout_bytes_delivered;
                out[out_len] = '\0';
            }
            if (poll.stderr_bytes_delivered > 0 &&
                err_len + poll.stderr_bytes_delivered < sizeof(err)) {
                memcpy(err + err_len, chunk_e, (size_t)poll.stderr_bytes_delivered);
                err_len += (size_t)poll.stderr_bytes_delivered;
                err[err_len] = '\0';
            }
            if (poll.terminal && poll.stdout_bytes_delivered == 0 &&
                poll.stderr_bytes_delivered == 0) {
                terminal = 1;
                break;
            }
        }
    }
    RtOwnedProcessResultV2 res;
    memset(&res, 0, sizeof(res));
    bool collected = started && srec.accepted && rt_process_owned_collect_v2(tok, &res);

    const char* after = getenv("_SIMPLE_STACK_SET");
    int parent_after = has_env_key_raw("_SIMPLE_STACK_SET") &&
                       after != NULL && strcmp(after, marker_val) == 0;

    if (had_marker) setenv("_SIMPLE_STACK_SET", saved_val, 1);
    else unsetenv("_SIMPLE_STACK_SET");
    unsetenv("SIMPLE_TEST_KEEP");
    unsetenv("_SIMPLE_STACK_SET_EXTRA");

    check(label,
          seeded && parent_before == 1 && parent_after == 1 &&
          started && srec.accepted && terminal && collected &&
          res.reaped && res.exit_code == 0 &&
          strstr(out, "STACK_ENV_CLEAN") != NULL,
          err[0] ? err : "async child inherited _SIMPLE_STACK_SET or lost SIMPLE_TEST_KEEP");
}

int main(int argc, char** argv) {
    if (argc == 2 && strcmp(argv[1], "--child") == 0) return child_mode();
    const char* self = (argc >= 1 && argv[0] && argv[0][0]) ? argv[0] : NULL;
    if (!self) {
        fprintf(stderr, "missing argv[0]\n");
        return 2;
    }

    run_sync_probe(self, "sync bounded strips _SIMPLE_STACK_SET=1 and preserves SIMPLE_TEST_KEEP=yes + _SIMPLE_STACK_SET_EXTRA=keep", "1");
    run_sync_probe(self, "sync bounded strips empty-present _SIMPLE_STACK_SET= and preserves SIMPLE_TEST_KEEP=yes + _SIMPLE_STACK_SET_EXTRA=keep", "");
    run_async_probe(self, "async v2 strips _SIMPLE_STACK_SET=1 and preserves SIMPLE_TEST_KEEP=yes + _SIMPLE_STACK_SET_EXTRA=keep", "1", 0);
#ifdef __linux__
    run_async_probe(self, "async v3 strips _SIMPLE_STACK_SET=1 and preserves SIMPLE_TEST_KEEP=yes + _SIMPLE_STACK_SET_EXTRA=keep", "1", 1);
#endif

    printf("%s: %d failure(s) over %d check(s)\n",
           failures ? "FAIL" : "PASS", failures, checks);
    return failures ? 1 : 0;
}

#else

#include <stdio.h>

int main(void) {
    puts("SKIP: rt_process_owned_stack_marker_selfcheck requires a Linux or Darwin host");
    return 77;
}

#endif
