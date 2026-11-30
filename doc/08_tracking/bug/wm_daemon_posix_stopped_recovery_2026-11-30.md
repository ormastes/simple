# WM daemon health can report recovery with the stopped daemon still alive

Status is open. The native termination behavior is reproduced. End-to-end WM recovery still needs a source-matched admitted CLI on Linux.

The live-PID branch in `wm_daemon_ensure_healthy` ignores the result of `process_kill(pid)`, waits 250 ms, unlinks the lock, and prints that it killed the daemon. The standalone Core-C owner on POSIX sends SIGTERM. A stopped process cannot act on that signal until it resumes. The SDK lock record binds a PID, a wall-clock timestamp, and a generation nonce. It carries no kernel birth identity or retained process capability for a separate recovery CLI. [WM health owner](../../../src/app/play/wm_daemon_ensure.spl#L58) · [Core-C termination owner](../../../src/runtime/runtime_process.c#L149) · [Daemon lock owner](../../../src/lib/nogc_sync_mut/daemon_sdk/lock.spl#L29)

## Native control

Tested source `9c73fbd41a267ba9ab4b47b700054701a81dc0ab`. The Linux control linked `rt_process_kill` from the unmodified `runtime_process.c` and signaled only the child it forked. It exited 0 and reported `core_c_stop_control=PASS sent_signal=true remained_stopped=true delivered_after_continue=true`.

| Evidence | SHA-256 |
| --- | --- |
| `runtime_process.c` | `3bb5bc2ce0ea52e69046fdd39dd0e556e65363d0354ee59f310abb914f9e7b95` |
| Control source below | `98014abb44ff1cc18fc51253005c431e2ac3ec5ba9847874ffa2f3370211adf5` |
| Linked Linux control | `2dc879ddbda39872155885baca24acda1db55613d33e5fb80baacec8cc2134dd` |
| Result log | `663a31a289769f0527be85a948c17e953b651dae23f3e49b0e95414da26e4b2b` |

Save the control as `stopped-child-control.c` in a private scratch directory and set `repo` to the pinned checkout.

```sh
clang -std=gnu11 -O2 -ffunction-sections -fdata-sections \
    -DSIMPLE_CORE_C_STANDALONE=1 -DSIMPLE_ABI_VERSION=1 -DSIMPLE_ABI_VERSION_DEFERRED=0 \
    -I "$repo/src/runtime" -I "$repo/src/runtime/platform" \
    -c "$repo/src/runtime/runtime_process.c" -o runtime_process.o
clang -Wl,--gc-sections stopped-child-control.c runtime_process.o -o stopped-child-control
timeout --kill-after=1s 8s ./stopped-child-control
```

```c
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern bool rt_process_kill(int64_t pid);

int main(void) {
    pid_t child = fork();
    if (child < 0) return 2;
    if (child == 0) {
        signal(SIGTERM, SIG_DFL);
        sleep(3);
        _exit(0);
    }

    int status = 0;
    if (kill(child, SIGSTOP) != 0 || waitpid(child, &status, WUNTRACED) != child ||
        !WIFSTOPPED(status) || !rt_process_kill(child)) {
        kill(child, SIGCONT);
        waitpid(child, &status, 0);
        return 3;
    }

    const struct timespec delay = { .tv_sec = 0, .tv_nsec = 100000000 };
    nanosleep(&delay, NULL);
    pid_t observed = waitpid(child, &status, WNOHANG);
    if (observed != 0) return 4;
    if (kill(child, SIGCONT) != 0 ||
        waitpid(child, &status, 0) != child ||
        !WIFSIGNALED(status) || WTERMSIG(status) != SIGTERM) return 5;

    puts("core_c_stop_control=PASS sent_signal=true remained_stopped=true delivered_after_continue=true");
    return 0;
}
```

## Live acceptance

With an admitted source-matched Linux CLI, use the isolated WM evidence wrapper. A stopped original daemon must exit before its exact lock generation is retired, and a replacement must become responsive. Include a stale-lock control and an identity-mismatch control that leaves the unrelated process and replacement lock intact. [WM recovery evidence wrapper](../../../scripts/check/check-wm-daemon-health-recovery-evidence.shs)
