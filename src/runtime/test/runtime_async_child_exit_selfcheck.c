/*
 * runtime_async_child_exit_selfcheck.c — child-exit completion of the async
 * completion driver (spl_driver_submit_child_exit, 2026-12-16).
 *
 * Proves, on the host backend (IOCP / io_uring / epoll / kqueue):
 *   1. N=40 children: every registration yields exactly ONE completion whose
 *      result is that child's exit code; no completion is lost or doubled.
 *   2. A child that exited BEFORE registration still completes.
 *   3. A cancelled registration delivers nothing, even after the child dies.
 *   4. Destroying a driver with pending registrations does not crash and
 *      leaks no handle / fd.
 *   5. Measurement (printed, not asserted): coordinator CPU ms + wall ms +
 *      peak RSS for 40 children of ~1.5 s, poll path (probe every child +
 *      adaptive sleep <= 25 ms, the pre-#17725 shape) vs completion path
 *      (one blocking poll). The driver never reaps on POSIX (WNOWAIT), so the
 *      selfcheck reaps each child with waitpid at the end exactly as a
 *      coordinator's process_wait would.
 *
 * Build (Windows, clang only — never GCC):
 *   clang -std=gnu11 -O1 -I src/runtime/platform src/runtime/test/runtime_async_child_exit_selfcheck.c \
 *         src/runtime/platform/async_driver.c src/runtime/platform/async_windows.c -lws2_32 -lmswsock -o selfcheck
 * Build (Linux):
 *   clang -std=gnu11 -O1 -pthread -I src/runtime/platform ... async_driver.c async_linux_uring.c async_linux_epoll.c
 *   (-DSPL_HAS_IO_URING -luring to exercise the io_uring arm; epoll otherwise)
 * Build (macOS/FreeBSD): ... async_driver.c async_macos.c | async_freebsd.c
 *
 * The child is this executable re-executed as `--child <code> <sleep_ms>`.
 * Exit 0 = PASS, 1 = FAIL, 77 = SKIP (backend without the arm).
 */
#include "../platform/async_driver.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <winsock2.h>
#  include <windows.h>
#  include <psapi.h>
#else
#  include <unistd.h>
#  include <sys/types.h>
#  include <sys/wait.h>
#  include <sys/time.h>
#  include <sys/resource.h>
#  include <signal.h>
#  include <time.h>
#  include <dirent.h>
#endif

/* async_driver.c's text helper for poll payloads; this selfcheck never reads
 * payload data, so a null string is sufficient. */
int64_t rt_string_new(const uint8_t* bytes, uint64_t len) { (void)bytes; (void)len; return 0; }
#if defined(__linux__)
/* The legacy rt_epoll_wait FFI in async_linux_epoll.c builds a SplArray; this
 * selfcheck never calls it, so the two helpers only need to link. */
typedef struct SplArray SplArray;
SplArray* spl_array_new(void) { return NULL; }
void spl_array_push_i64(SplArray* a, int64_t n) { (void)a; (void)n; }
#endif

#define N_CHILDREN 40
#define MEASURE_SLEEP_MS 1500

static int g_failures = 0;
#define CHECK(cond, ...) do { if (!(cond)) { g_failures++; fprintf(stderr, "FAIL: " __VA_ARGS__); fputc('\n', stderr); } } while (0)

typedef struct {
    int64_t pid;
#if defined(_WIN32)
    HANDLE  handle;   /* the "spawn's retained handle" that pins the pid */
#endif
} child_t;

static char g_self[4096];

/* ---- platform shims ---- */

static int64_t now_ms(void) {
#if defined(_WIN32)
    LARGE_INTEGER f, c; QueryPerformanceFrequency(&f); QueryPerformanceCounter(&c);
    return (int64_t)(c.QuadPart * 1000 / f.QuadPart);
#else
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
#endif
}

static int64_t cpu_us(void) {
#if defined(_WIN32)
    FILETIME c, e, k, u; GetProcessTimes(GetCurrentProcess(), &c, &e, &k, &u);
    ULARGE_INTEGER ku, uu; ku.LowPart = k.dwLowDateTime; ku.HighPart = k.dwHighDateTime;
    uu.LowPart = u.dwLowDateTime; uu.HighPart = u.dwHighDateTime;
    return (int64_t)((ku.QuadPart + uu.QuadPart) / 10);
#else
    struct rusage ru; getrusage(RUSAGE_SELF, &ru);
    return (int64_t)ru.ru_utime.tv_sec * 1000000 + ru.ru_utime.tv_usec +
           (int64_t)ru.ru_stime.tv_sec * 1000000 + ru.ru_stime.tv_usec;
#endif
}

/* Fine-grained CPU: process cycle count on Windows (GetProcessTimes ticks at
 * 15.6 ms), CLOCK_PROCESS_CPUTIME_ID nanoseconds elsewhere. */
static int64_t cpu_cycles(void) {
#if defined(_WIN32)
    ULONG64 cycles = 0; QueryProcessCycleTime(GetCurrentProcess(), &cycles);
    return (int64_t)cycles;
#else
    struct timespec ts; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + ts.tv_nsec;
#endif
}

static int64_t peak_rss_kib(void) {
#if defined(_WIN32)
    PROCESS_MEMORY_COUNTERS pmc; pmc.cb = sizeof(pmc);
    if (!GetProcessMemoryInfo(GetCurrentProcess(), &pmc, sizeof(pmc))) return -1;
    return (int64_t)(pmc.PeakWorkingSetSize / 1024);
#else
    struct rusage ru; getrusage(RUSAGE_SELF, &ru);
#  if defined(__APPLE__)
    return (int64_t)ru.ru_maxrss / 1024;
#  else
    return (int64_t)ru.ru_maxrss;
#  endif
#endif
}

/* Kernel object count owned by this process: handles on Windows, fds on POSIX. */
static int64_t object_count(void) {
#if defined(_WIN32)
    DWORD n = 0; GetProcessHandleCount(GetCurrentProcess(), &n); return (int64_t)n;
#else
    DIR* d = opendir("/dev/fd");
    if (!d) d = opendir("/proc/self/fd");
    if (!d) return -1;
    int64_t n = 0; struct dirent* e;
    while ((e = readdir(d)) != NULL) if (e->d_name[0] != '.') n++;
    closedir(d);
    return n;
#endif
}

static void sleep_ms(int64_t ms) {
#if defined(_WIN32)
    Sleep((DWORD)ms);
#else
    struct timespec ts = { (time_t)(ms / 1000), (long)((ms % 1000) * 1000000L) };
    nanosleep(&ts, NULL);
#endif
}

static int spawn_child(child_t* out, int code, int sleep_ms_arg) {
    memset(out, 0, sizeof(*out));
#if defined(_WIN32)
    char cmd[4096 + 64];
    snprintf(cmd, sizeof(cmd), "\"%s\" --child %d %d", g_self, code, sleep_ms_arg);
    STARTUPINFOA si; memset(&si, 0, sizeof(si)); si.cb = sizeof(si);
    PROCESS_INFORMATION pi; memset(&pi, 0, sizeof(pi));
    if (!CreateProcessA(NULL, cmd, NULL, NULL, FALSE, CREATE_NO_WINDOW, NULL, NULL, &si, &pi))
        return -1;
    CloseHandle(pi.hThread);
    out->handle = pi.hProcess;
    out->pid = (int64_t)pi.dwProcessId;
    return 0;
#else
    char code_s[16], sleep_s[16];
    snprintf(code_s, sizeof(code_s), "%d", code);
    snprintf(sleep_s, sizeof(sleep_s), "%d", sleep_ms_arg);
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        execl(g_self, g_self, "--child", code_s, sleep_s, (char*)NULL);
        _exit(127);
    }
    out->pid = (int64_t)pid;
    return 0;
#endif
}

/* Non-blocking probe, the coordinator's poll-path shape: 0 = running, else exited. */
static int probe_exited(const child_t* c) {
#if defined(_WIN32)
    return WaitForSingleObject(c->handle, 0) == WAIT_OBJECT_0;
#else
    siginfo_t si; memset(&si, 0, sizeof(si));
    if (waitid(P_PID, (id_t)c->pid, &si, WEXITED | WNOHANG | WNOWAIT) != 0) return 1;
    return si.si_pid != 0;
#endif
}

/* The coordinator's reap, after the completion: releases the retained handle
 * (Windows) or the zombie (POSIX). Returns the exit code. */
static int reap_child(child_t* c) {
#if defined(_WIN32)
    WaitForSingleObject(c->handle, 5000);
    DWORD code = 0; GetExitCodeProcess(c->handle, &code);
    CloseHandle(c->handle); c->handle = NULL;
    return (int)code;
#else
    int status = 0;
    if (waitpid((pid_t)c->pid, &status, 0) < 0) return -1;
    return WIFEXITED(status) ? WEXITSTATUS(status) : -(128 + WTERMSIG(status));
#endif
}

static void kill_child(child_t* c) {
#if defined(_WIN32)
    TerminateProcess(c->handle, 9);
#else
    kill((pid_t)c->pid, SIGKILL);
#endif
}

static int adaptive_pause_ms(int round) {
    if (round >= 30) return 25;
    if (round >= 10) return 10;
    if (round >= 3) return 5;
    if (round >= 1) return 2;
    return 1;
}

/* ---- scenarios ---- */

static int scenario_exactly_once(spl_driver* d) {
    child_t kids[N_CHILDREN];
    int64_t ops[N_CHILDREN];
    int seen[N_CHILDREN];
    memset(seen, 0, sizeof(seen));
    for (int i = 0; i < N_CHILDREN; i++) {
        CHECK(spawn_child(&kids[i], i % 7 + 1, 50 + (i % 5) * 40) == 0, "spawn %d", i);
        ops[i] = spl_driver_submit_child_exit(d, kids[i].pid);
        CHECK(ops[i] > 0, "submit_child_exit(%lld) -> %lld", (long long)kids[i].pid, (long long)ops[i]);
    }
    spl_driver_flush(d);
    spl_completion out[8];
    int delivered = 0;
    int64_t deadline = now_ms() + 10000;
    while (delivered < N_CHILDREN && now_ms() < deadline) {
        int64_t n = spl_driver_poll(d, out, 8, 200);
        for (int64_t k = 0; k < n; k++) {
            int idx = -1;
            for (int i = 0; i < N_CHILDREN; i++) if (ops[i] == out[k].id) { idx = i; break; }
            CHECK(idx >= 0, "completion for unknown op %lld", (long long)out[k].id);
            if (idx < 0) continue;
            CHECK(seen[idx] == 0, "op %lld delivered twice", (long long)out[k].id);
            seen[idx]++;
            CHECK(out[k].result == idx % 7 + 1, "child %d: result %lld, expected %d",
                  idx, (long long)out[k].result, idx % 7 + 1);
            delivered++;
            spl_completion_release(&out[k]);
        }
    }
    CHECK(delivered == N_CHILDREN, "delivered %d of %d", delivered, N_CHILDREN);
    /* No late duplicates. */
    int64_t extra = spl_driver_poll(d, out, 8, 50);
    CHECK(extra == 0, "%lld stray completion(s) after all delivered", (long long)extra);
    for (int i = 0; i < N_CHILDREN; i++) {
        int code = reap_child(&kids[i]);
        CHECK(code == i % 7 + 1, "reap child %d -> %d (completion did not consume the status)", i, code);
    }
    printf("scenario exactly-once: %d children, %d completions, 0 duplicates\n", N_CHILDREN, delivered);
    return 0;
}

static int scenario_pre_exited(spl_driver* d) {
    child_t c;
    CHECK(spawn_child(&c, 3, 0) == 0, "spawn pre-exited");
    int64_t deadline = now_ms() + 5000;
    while (!probe_exited(&c) && now_ms() < deadline) sleep_ms(5);
    CHECK(probe_exited(&c), "pre-exited child did not exit in time");
    int64_t op = spl_driver_submit_child_exit(d, c.pid);
    CHECK(op > 0, "submit on already-exited child -> %lld", (long long)op);
    spl_driver_flush(d);
    spl_completion out[2];
    int64_t n = spl_driver_poll(d, out, 2, 2000);
    CHECK(n == 1 && out[0].id == op, "pre-exited: %lld completion(s)", (long long)n);
    if (n == 1) CHECK(out[0].result == 3, "pre-exited result %lld", (long long)out[0].result);
    for (int64_t k = 0; k < n; k++) spl_completion_release(&out[k]);
    reap_child(&c);
    printf("scenario pre-exited: delivered\n");
    return 0;
}

static int scenario_cancel(spl_driver* d) {
    child_t c;
    CHECK(spawn_child(&c, 5, 3000) == 0, "spawn cancel child");
    int64_t op = spl_driver_submit_child_exit(d, c.pid);
    CHECK(op > 0, "submit cancel child -> %lld", (long long)op);
    spl_driver_flush(d);
    CHECK(spl_driver_cancel(d, op), "cancel returned false");
    kill_child(&c);
    spl_completion out[2];
    int64_t n = spl_driver_poll(d, out, 2, 300);
    /* A backend that reports the cancellation as a completion (io_uring
     * -ECANCELED) is acceptable only if it names the op and never the exit. */
    for (int64_t k = 0; k < n; k++) {
        CHECK(out[k].id == op && out[k].result < 0,
              "cancelled op produced an exit completion id=%lld result=%lld",
              (long long)out[k].id, (long long)out[k].result);
        spl_completion_release(&out[k]);
    }
    reap_child(&c);
    printf("scenario cancel: %lld control completion(s), no exit delivered\n", (long long)n);
    return 0;
}

static int scenario_destroy_pending(void) {
    int64_t before = object_count();
    spl_driver* d = spl_driver_create(64);
    CHECK(d != NULL, "create for destroy-pending");
    child_t kids[4];
    for (int i = 0; i < 4; i++) {
        CHECK(spawn_child(&kids[i], 1, 1500) == 0, "spawn destroy child %d", i);
        CHECK(spl_driver_submit_child_exit(d, kids[i].pid) > 0, "submit destroy child %d", i);
    }
    spl_driver_flush(d);
    spl_driver_destroy(d);
    for (int i = 0; i < 4; i++) { kill_child(&kids[i]); reap_child(&kids[i]); }
    int64_t after = object_count();
    CHECK(after <= before, "object leak after destroy with pending: before=%lld after=%lld",
          (long long)before, (long long)after);
    printf("scenario destroy-pending: objects before=%lld after=%lld\n", (long long)before, (long long)after);
    return 0;
}

static void measure(void) {
    child_t kids[N_CHILDREN];
    /* --- poll path (pre-completion shape) --- */
    for (int i = 0; i < N_CHILDREN; i++) spawn_child(&kids[i], 0, MEASURE_SLEEP_MS);
    int64_t cpu0 = cpu_us(), cyc0 = cpu_cycles(), t0 = now_ms();
    int done = 0, round = 0, total_rounds = 0; int exited[N_CHILDREN]; memset(exited, 0, sizeof(exited));
    while (done < N_CHILDREN) {
        int progressed = 0;
        for (int i = 0; i < N_CHILDREN; i++) {
            if (!exited[i] && probe_exited(&kids[i])) { exited[i] = 1; done++; progressed = 1; }
        }
        total_rounds++;
        if (progressed) round = 0; else { sleep_ms(adaptive_pause_ms(round)); round++; }
    }
    int64_t poll_cpu = cpu_us() - cpu0, poll_cycles = cpu_cycles() - cyc0, poll_wall = now_ms() - t0; int64_t poll_rounds = total_rounds;
    for (int i = 0; i < N_CHILDREN; i++) reap_child(&kids[i]);

    /* --- completion path --- */
    spl_driver* d = spl_driver_create(64);
    for (int i = 0; i < N_CHILDREN; i++) spawn_child(&kids[i], 0, MEASURE_SLEEP_MS);
    cpu0 = cpu_us(); cyc0 = cpu_cycles(); t0 = now_ms();
    for (int i = 0; i < N_CHILDREN; i++) spl_driver_submit_child_exit(d, kids[i].pid);
    spl_driver_flush(d);
    done = 0; int64_t cmp_rounds = 0;
    spl_completion out[16];
    while (done < N_CHILDREN) {
        int64_t n = spl_driver_poll(d, out, 16, 1000);
        cmp_rounds++;
        for (int64_t k = 0; k < n; k++) { done++; spl_completion_release(&out[k]); }
        if (n <= 0 && now_ms() - t0 > 10000) break;
    }
    int64_t cmp_cpu = cpu_us() - cpu0, cmp_cycles = cpu_cycles() - cyc0, cmp_wall = now_ms() - t0;
    for (int i = 0; i < N_CHILDREN; i++) reap_child(&kids[i]);
    spl_driver_destroy(d);

    /* cpu is microseconds of user+system time; on Windows GetProcessTimes
     * ticks at 15.6 ms, so `cycles` (QueryProcessCycleTime) is the fine
     * reading there and the wake-up / probe counts are the portable one. */
    printf("measure: %d children x %d ms | poll path: cpu=%lld us cycles=%lld wall=%lld ms (%.2f%% CPU, %lld rounds, %lld probes) | "
           "completion path: cpu=%lld us cycles=%lld wall=%lld ms (%.2f%% CPU, %lld wakeups) | peak_rss=%lld KiB\n",
           N_CHILDREN, MEASURE_SLEEP_MS,
           (long long)poll_cpu, (long long)poll_cycles, (long long)poll_wall,
           poll_wall > 0 ? 0.1 * poll_cpu / poll_wall : 0.0,
           (long long)poll_rounds, (long long)poll_rounds * N_CHILDREN,
           (long long)cmp_cpu, (long long)cmp_cycles, (long long)cmp_wall,
           cmp_wall > 0 ? 0.1 * cmp_cpu / cmp_wall : 0.0, (long long)cmp_rounds,
           (long long)peak_rss_kib());
}

int main(int argc, char** argv) {
    if (argc == 4 && strcmp(argv[1], "--child") == 0) {
        int code = atoi(argv[2]);
        int ms = atoi(argv[3]);
        if (ms > 0) sleep_ms(ms);
        return code;
    }
#if defined(_WIN32)
    GetModuleFileNameA(NULL, g_self, sizeof(g_self));
    WSADATA wsa; WSAStartup(MAKEWORD(2, 2), &wsa);
#else
    ssize_t n = readlink("/proc/self/exe", g_self, sizeof(g_self) - 1);
    if (n > 0) g_self[n] = 0; else snprintf(g_self, sizeof(g_self), "%s", argv[0]);
#endif
    spl_driver* d = spl_driver_create(64);
    if (!d) { puts("runtime_async_child_exit_selfcheck: ERROR driver create failed"); return 1; }
    printf("backend: %s\n", spl_driver_backend_name(d));
    {
        /* capability probe on our own (live) pid: a backend without the arm
         * answers -ENOTSUP and this selfcheck SKIPs rather than passing vacuously */
#if defined(_WIN32)
        int64_t probe = spl_driver_submit_child_exit(d, (int64_t)GetCurrentProcessId());
#else
        int64_t probe = spl_driver_submit_child_exit(d, (int64_t)getpid());
#endif
        if (probe == -ENOTSUP) {
            puts("runtime_async_child_exit_selfcheck: SKIP (backend has no child-exit arm)");
            spl_driver_destroy(d);
            return 77;
        }
        CHECK(probe > 0, "probe on own pid -> %lld", (long long)probe);
        if (probe > 0) {
            spl_driver_flush(d);
            spl_driver_cancel(d, probe);
            spl_driver_flush(d);
            spl_completion pout[2];
            int64_t pn = spl_driver_poll(d, pout, 2, 50);
            for (int64_t k = 0; k < pn; k++) spl_completion_release(&pout[k]);
        }
    }
    {
        /* Warm the OS wait machinery (Windows thread-pool wait threads are
         * process-wide, created on first use, and are not per-registration
         * state) so the leak check below measures registrations only. */
        child_t warm; spawn_child(&warm, 0, 0);
        int64_t wop = spl_driver_submit_child_exit(d, warm.pid);
        spl_driver_flush(d);
        spl_completion wout[2];
        int64_t wn = spl_driver_poll(d, wout, 2, 3000);
        CHECK(wn == 1 && wout[0].id == wop, "warm-up completion");
        for (int64_t k = 0; k < wn; k++) spl_completion_release(&wout[k]);
        reap_child(&warm);
    }
    int64_t objects_start = object_count();
    scenario_exactly_once(d);
    scenario_pre_exited(d);
    scenario_cancel(d);
    spl_driver_destroy(d);
    scenario_destroy_pending();
    int64_t objects_end = object_count();
    CHECK(objects_end <= objects_start, "object leak across scenarios: start=%lld end=%lld",
          (long long)objects_start, (long long)objects_end);
    printf("objects: start=%lld end=%lld\n", (long long)objects_start, (long long)objects_end);
    if (getenv("CHILD_EXIT_SELFCHECK_NO_MEASURE") == NULL) measure();
    if (g_failures) { printf("runtime_async_child_exit_selfcheck: FAIL (%d)\n", g_failures); return 1; }
    puts("runtime_async_child_exit_selfcheck: PASS");
    return 0;
}
