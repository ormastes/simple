/* Real POSIX SIGSTOP recovery selfcheck for standalone core-C rt_process_kill.
 * Verifies that rt_process_kill(pid) escalates from SIGTERM to SIGKILL when a
 * target process is stopped via SIGSTOP (cannot deliver SIGTERM), reaps children
 * cleanly, and returns false on invalid/missing PIDs (ESRCH).
 */
#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: POSIX-only SIGSTOP recovery check"); return 77; }
#else
#define _POSIX_C_SOURCE 200809L
#include "runtime.h"
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>

static int failures = 0;
#define CHECK(cond, label) do { \
    if (!(cond)) { \
        failures++; \
        fprintf(stderr, "FAIL: %s (errno=%d)\n", (label), errno); \
    } \
} while (0)

int main(void) {
    CHECK(!rt_process_kill(0), "pid 0 rejected");
    CHECK(!rt_process_kill(-1), "negative pid rejected");
    CHECK(!rt_process_kill(999999999LL), "nonexistent pid returns false");

    /* 1. Child stopped with SIGSTOP must be terminated via SIGKILL escalation. */
    pid_t stopped = fork();
    if (stopped < 0) return 2;
    if (stopped == 0) {
        for (;;) pause();
        _exit(0);
    }
    CHECK(kill(stopped, SIGSTOP) == 0, "stop child with SIGSTOP");
    int st = 0;
    CHECK(waitpid(stopped, &st, WUNTRACED) == stopped && WIFSTOPPED(st),
          "observe child stopped before kill");
    CHECK(rt_process_kill((int64_t)stopped), "rt_process_kill succeeds on SIGSTOPped child");
    CHECK(!rt_process_is_running((int64_t)stopped), "SIGSTOPped child no longer running");
    CHECK(waitpid(stopped, &st, WNOHANG) == -1 && errno == ECHILD,
          "SIGSTOPped child was reaped cleanly");

    /* 2. Normal child also terminates and is reaped cleanly. */
    pid_t normal = fork();
    if (normal < 0) return 2;
    if (normal == 0) {
        for (;;) pause();
        _exit(0);
    }
    CHECK(rt_process_kill((int64_t)normal), "rt_process_kill succeeds on normal child");
    CHECK(!rt_process_is_running((int64_t)normal), "normal child no longer running");

    fprintf(stderr, "wm_daemon_stop_kill_selfcheck: failures=%d\n", failures);
    return failures != 0 ? 1 : 0;
}
#endif
