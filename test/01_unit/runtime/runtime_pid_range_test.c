/* A pid outside the OS range must never reach kill() or waitpid():
 * 4294967295 becomes -1 as pid_t, and kill(-1) signals every process of the
 * user. Linked with --wrap, so a wrong call is recorded and never made. */
#include "runtime.h"
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/types.h>
#include <unistd.h>

bool rt_process_is_running(int64_t pid);
#ifdef HOSTED /* runtime.c has no rt_process_exists */
#define rt_process_exists rt_process_is_running
#else
bool rt_process_exists(int64_t pid);
#endif
bool rt_process_kill(int64_t pid);
int64_t rt_process_wait(int64_t pid, int64_t timeout_ms);

static int calls;
int __wrap_kill(pid_t pid, int sig) { calls++; printf("kill(%d, %d)\n", (int)pid, sig); return 0; }
pid_t __wrap_waitpid(pid_t pid, int* status, int options) {
    (void)options;
    calls++;
    printf("waitpid(%d)\n", (int)pid);
    *status = 0;
    return 0;
}

int main(void) {
    const int64_t bad[] = {4294967295LL, 4294967294LL, 2147483648LL, 4294967296LL, 4294967297LL, INT64_MAX, 0, -1, INT64_MIN};
    int wrong = 0;
    for (size_t i = 0; i < sizeof bad / sizeof bad[0]; i++) {
        wrong += rt_process_is_running(bad[i]);
        wrong += rt_process_exists(bad[i]);
        wrong += rt_process_kill(bad[i]);
        wrong += rt_process_wait(bad[i], 0) != -1;
        wrong += rt_process_wait(bad[i], 5) != -1;
    }
    int refused = calls == 0 && wrong == 0;
    /* The stand-ins are really in the path: a good pid reaches them. */
    int reached = rt_process_exists(getpid()) && calls > 0;
    printf("%s\n", refused && reached ? "ok" : "wrong");
    return refused && reached ? 0 : 1;
}
