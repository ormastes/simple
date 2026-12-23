/* rt_process_run stops at its output limit, and no pid above INT32_MAX reaches
 * the kernel. Built and run by run_process_limits_test.shs, which renames
 * kill() to recorded_kill(): no signal ever leaves this program. */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/types.h>
#include "runtime.h"

int64_t rt_process_run(const char* cmd, uint64_t cmd_len, SplArray* args);
bool rt_process_exists(int64_t pid);

static int signals_sent;
int recorded_kill(pid_t pid, int signal) {
    (void)signal;
    printf("  kill(%d) was called\n", (int)pid);
    signals_sent++;
    errno = ESRCH;
    return -1;
}

static int failed;
static void check(const char* name, int ok) {
    printf("%s %s\n", ok ? "ok  " : "FAIL", name);
    if (!ok) failed = 1;
}

static int64_t run(const char* script, const char** out, const char** err) {
    SplArray* args = rt_array_new(2);
    rt_array_push(args, rt_string_new((const uint8_t*)"-c", 2));
    rt_array_push(args, rt_string_new((const uint8_t*)script, strlen(script)));
    SplArray* result = (SplArray*)(uintptr_t)rt_process_run("sh", 2, args);
    *out = (const char*)rt_string_data(rt_array_get(result, 0));
    *err = (const char*)rt_string_data(rt_array_get(result, 1));
    return rt_value_as_int(rt_array_get(result, 2));
}

int main(void) {
    const char *out, *err;
    const char* message = "process output is larger than the limit";
    int64_t code = run("echo out; echo err >&2; exit 7", &out, &err);
    check("small output is returned with the exit code",
          code == 7 && strcmp(out, "out\n") == 0 && strcmp(err, "err\n") == 0);
    code = run("head -c 65536 /dev/zero | tr '\\0' x", &out, &err);
    check("output of exactly the limit is returned", code == 0 && strlen(out) == 65536);
    code = run("exec yes", &out, &err);
    check("a child that never stops writing is ended with an error",
          code == -1 && out[0] == 0 && strcmp(err, message) == 0);
    code = run("head -c 65537 /dev/zero >&2", &out, &err);
    check("an error stream over the limit is an error", code == -1 && out[0] == 0 && strcmp(err, message) == 0);
    code = run("trap '' PIPE; exec yes", &out, &err);
    check("a stdout child ignoring SIGPIPE is killed and reaped",
          code == -1 && out[0] == 0 && strcmp(err, message) == 0);
    code = run("trap '' PIPE; while :; do printf '0123456789abcdef0123456789abcdef\\n' >&2; done", &out, &err);
    check("a stderr child ignoring SIGPIPE is killed and reaped",
          code == -1 && out[0] == 0 && strcmp(err, message) == 0);

    int64_t pids[] = {4294967295LL, 4294967297LL, 2147483648LL, INT64_MAX};
    int refused = 1;
    for (int i = 0; i < 4; i++) {
        refused &= !rt_process_kill(pids[i]);
        refused &= !rt_process_is_running(pids[i]);
        refused &= !rt_process_exists(pids[i]);
        refused &= rt_process_wait(pids[i], 1) == -1;
    }
    check("a pid above INT32_MAX is refused before any signal", refused && signals_sent == 0);
    return failed;
}
