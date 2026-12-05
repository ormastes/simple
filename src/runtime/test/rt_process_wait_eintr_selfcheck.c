/* Non-Windows test: the POSIX/Linux/macOS APIs it uses have no Windows build here. */
#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_process_wait_eintr_selfcheck is POSIX-only; no Windows build"); return 77; }
#else
/* Self-check: rt_process_wait() must survive an interrupted wait and must
 * report a signal-terminated child distinguishably from a failed wait.
 *
 * Regression pinned (doc/08_tracking/bug/
 * native_build_wrapper_wait_eintr_misreported_as_abnormal_2026-08-23.md):
 * runtime_process.c's rt_process_wait() did `if (waitpid(...) < 0) return -1;`
 * with no EINTR retry, and collapsed every non-WIFEXITED status onto the same
 * -1. Both feed src/lib/nogc_sync_mut/io/process_ops.spl's
 * process_run_timeout_live(), whose -1 branch printed "native-build worker
 * wrapper exited abnormally (signal or wait failure, code -1)" and then killed
 * the worker's whole SESSION -- turning a signal delivered to the WRAPPER into
 * a lost ~70-minute stage1 attempt. Three independent lanes hit it in one
 * window.
 *
 * Proves two things about the real function in runtime_process.c:
 *   1. a wait interrupted by a signal whose handler is installed WITHOUT
 *      SA_RESTART is RETRIED, and still returns the child's true exit code
 *      (pre-fix: -1, "abnormal");
 *   2. a child killed by SIGKILL reports -(128+SIGKILL) (=-137; sign flipped
 *      by dcb322dc971 / 25fc07c2c7f so callers testing "< 0" still see a
 *      failure), not -1, so the
 *      caller can tell "died by signal" from "I could not determine status".
 *
 * Build + run (Linux/POSIX):
 *   sh scripts/check/check-process-wait-eintr-retry.shs --native-only
 *
 * Exit 0 = PASS, 1 = FAIL.
 */
#include <errno.h>
#include <stdio.h>
#include <stdint.h>
#include <signal.h>
#include <unistd.h>
#include <sys/time.h>
#include <sys/wait.h>

extern int64_t rt_process_wait(int64_t pid, int64_t timeout_ms);

static volatile sig_atomic_t g_ticks = 0;
static void on_alarm(int sig) { (void)sig; g_ticks++; }

static int failures = 0;
static void check(int ok, const char *what, int64_t got, int64_t want) {
    if (ok) { printf("  ok: %s (got %lld)\n", what, (long long)got); return; }
    printf("  FAIL: %s: got %lld, want %lld\n", what, (long long)got, (long long)want);
    failures++;
}

/* 1. Interrupted wait must be retried, not reported as failure. */
static void test_eintr_is_retried(void) {
    struct sigaction sa;
    sa.sa_handler = on_alarm;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;                  /* deliberately NOT SA_RESTART */
    if (sigaction(SIGALRM, &sa, NULL) != 0) { printf("  FAIL: sigaction\n"); failures++; return; }

    pid_t pid = fork();
    if (pid == 0) { usleep(600 * 1000); _exit(7); }
    if (pid < 0) { printf("  FAIL: fork\n"); failures++; return; }

    struct itimerval it;
    it.it_value.tv_sec = 0;  it.it_value.tv_usec = 60 * 1000;
    it.it_interval.tv_sec = 0; it.it_interval.tv_usec = 60 * 1000;
    setitimer(ITIMER_REAL, &it, NULL);

    int64_t code = rt_process_wait((int64_t)pid, 0);   /* blocking wait */

    it.it_value.tv_usec = 0; it.it_interval.tv_usec = 0;
    setitimer(ITIMER_REAL, &it, NULL);

    check(g_ticks > 0, "the wait really was interrupted at least once", (int64_t)g_ticks, 1);
    check(code == 7, "interrupted blocking wait retries and returns the child's exit code", code, 7);
    if (code == -1) {
        int status = 0;
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    }
}

/* 2. A signal-terminated child must be distinguishable from a wait failure. */
static void test_signal_death_is_not_minus_one(void) {
    pid_t pid = fork();
    if (pid == 0) { usleep(2000 * 1000); _exit(0); }
    if (pid < 0) { printf("  FAIL: fork\n"); failures++; return; }
    usleep(50 * 1000);
    kill(pid, SIGKILL);
    int64_t code = rt_process_wait((int64_t)pid, 5000);
    check(code == -(128 + SIGKILL), "SIGKILLed child reports -(128+signo), not the -1 error sentinel", code, -(128 + SIGKILL));
    check(code != -1, "signal death is never conflated with an indeterminate wait", code, -1);
}

int main(void) {
    printf("rt_process_wait EINTR/signal self-check\n");
    test_eintr_is_retried();
    test_signal_death_is_not_minus_one();
    if (failures) { printf("FAIL: %d check(s) failed\n", failures); return 1; }
    printf("PASS\n");
    return 0;
}

#endif /* !_WIN32 */
