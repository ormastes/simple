/* runtime_parent_watch.h — parent-process identity and parent-death watchdog.
 *
 * Exports (C lane; the Rust lane twin lives in
 * src/compiler_rust/runtime/src/value/sffi/file_io/file_ops.rs):
 *
 *   int64_t rt_getppid(void)
 *       Parent process id, or 0 when it cannot be determined.
 *       POSIX: getppid() — changes (to 1 or a subreaper) once the parent dies.
 *       Windows: th32ParentProcessID from a ToolHelp snapshot. Windows never
 *       reparents, so this value is FROZEN at creation and stays the same after
 *       the parent exits; it is an identity, not a liveness signal.
 *
 *   int64_t rt_parent_watchdog_start(int64_t expected_ppid, int64_t interval_ms)
 *       Starts one background thread (idempotent) that terminates the process
 *       with exit code 0 when the parent `expected_ppid` is gone.
 *       Returns 1 = started (or already running), 0 = not started (invalid
 *       ppid / thread creation failed), -1 = parent already gone (caller exits).
 *       POSIX: polls getppid() every interval_ms (min 100 ms), gone when it
 *       differs from expected_ppid.
 *       Windows: opens the parent ONCE with SYNCHRONIZE and blocks in
 *       WaitForSingleObject(INFINITE) — no polling. PID reuse: the open handle
 *       pins the PID for the watchdog's lifetime; the only reuse window is
 *       before the open, which is closed by rejecting a "parent" whose creation
 *       time is later than our own (a reused PID, so the real parent is gone).
 *
 * Why a thread: the MCP serve loop blocks in a stdin read that never returns
 * EOF when the pipe's write end is still inherited by another process, so a
 * between-requests check never fires (bug
 * 2026-12-16_orphaned_simple_mcp_servers_survive_dead_parent_windows).
 * Lockless: one CAS-guarded install flag, no locks.
 */
#ifndef SPL_RUNTIME_PARENT_WATCH_H
#define SPL_RUNTIME_PARENT_WATCH_H

#include <stdint.h>
#include <stdio.h>

#if defined(_WIN32)
#include <windows.h>
#include <tlhelp32.h>

static volatile LONG spl_parent_watch_installed = 0;

int64_t rt_getppid(void) {
    DWORD self = GetCurrentProcessId();
    int64_t parent = 0;
    HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
    if (snap == INVALID_HANDLE_VALUE) return 0;
    PROCESSENTRY32 entry;
    entry.dwSize = sizeof(entry);
    if (Process32First(snap, &entry)) {
        do {
            if (entry.th32ProcessID == self) {
                parent = (int64_t)entry.th32ParentProcessID;
                break;
            }
        } while (Process32Next(snap, &entry));
    }
    CloseHandle(snap);
    return parent;
}

static DWORD WINAPI spl_parent_watch_thread_win(LPVOID arg) {
    HANDLE parent = (HANDLE)arg;
    if (WaitForSingleObject(parent, INFINITE) == WAIT_OBJECT_0) {
        fprintf(stderr, "[simple-runtime] parent process exited, exiting\n");
        fflush(stderr);
        ExitProcess(0);
    }
    return 0;
}

static int spl_parent_watch_filetime_after(const FILETIME* a, const FILETIME* b) {
    ULARGE_INTEGER ua, ub;
    ua.LowPart = a->dwLowDateTime; ua.HighPart = a->dwHighDateTime;
    ub.LowPart = b->dwLowDateTime; ub.HighPart = b->dwHighDateTime;
    return ua.QuadPart > ub.QuadPart;
}

int64_t rt_parent_watchdog_start(int64_t expected_ppid, int64_t interval_ms) {
    (void)interval_ms;
    if (expected_ppid <= 0) return 0;
    if (spl_parent_watch_installed) return 1;
    HANDLE parent = OpenProcess(SYNCHRONIZE | PROCESS_QUERY_LIMITED_INFORMATION, FALSE, (DWORD)expected_ppid);
    if (parent == NULL) {
        /* ERROR_INVALID_PARAMETER = no such process. Access denied means it
         * exists but is protected: do not claim it is gone. */
        return GetLastError() == ERROR_INVALID_PARAMETER ? -1 : 0;
    }
    FILETIME p_create, self_create, unused1, unused2, unused3;
    if (GetProcessTimes(parent, &p_create, &unused1, &unused2, &unused3) &&
        GetProcessTimes(GetCurrentProcess(), &self_create, &unused1, &unused2, &unused3) &&
        spl_parent_watch_filetime_after(&p_create, &self_create)) {
        CloseHandle(parent); /* PID reused by a younger process: real parent is gone */
        return -1;
    }
    if (WaitForSingleObject(parent, 0) == WAIT_OBJECT_0) {
        CloseHandle(parent);
        return -1;
    }
    if (InterlockedCompareExchange(&spl_parent_watch_installed, 1, 0) != 0) {
        CloseHandle(parent);
        return 1;
    }
    HANDLE th = CreateThread(NULL, 64 * 1024, spl_parent_watch_thread_win, parent, 0, NULL);
    if (th == NULL) {
        CloseHandle(parent);
        InterlockedExchange(&spl_parent_watch_installed, 0);
        return 0;
    }
    CloseHandle(th);
    return 1;
}

#else /* POSIX */
#include <pthread.h>
#include <time.h>
#include <unistd.h>

static int spl_parent_watch_installed = 0;
static int64_t spl_parent_watch_expected = 0;
static int64_t spl_parent_watch_interval_ms = 1000;

int64_t rt_getppid(void) {
    return (int64_t)getppid();
}

static void* spl_parent_watch_thread_posix(void* arg) {
    (void)arg;
    struct timespec req;
    req.tv_sec = (time_t)(spl_parent_watch_interval_ms / 1000);
    req.tv_nsec = (long)((spl_parent_watch_interval_ms % 1000) * 1000000LL);
    for (;;) {
        nanosleep(&req, NULL);
        if ((int64_t)getppid() != spl_parent_watch_expected) {
            fprintf(stderr, "[simple-runtime] parent process exited, exiting\n");
            fflush(stderr);
            _exit(0);
        }
    }
    return NULL;
}

int64_t rt_parent_watchdog_start(int64_t expected_ppid, int64_t interval_ms) {
    if (expected_ppid <= 1) return 0;
    if ((int64_t)getppid() != expected_ppid) return -1;
    int expected = 0;
    if (!__atomic_compare_exchange_n(&spl_parent_watch_installed, &expected, 1, 0,
                                     __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
        return 1;
    }
    spl_parent_watch_expected = expected_ppid;
    spl_parent_watch_interval_ms = interval_ms < 100 ? 100 : interval_ms;
    pthread_t th;
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
    int rc = pthread_create(&th, &attr, spl_parent_watch_thread_posix, NULL);
    pthread_attr_destroy(&attr);
    if (rc != 0) {
        __atomic_store_n(&spl_parent_watch_installed, 0, __ATOMIC_SEQ_CST);
        return 0;
    }
    return 1;
}
#endif

#endif /* SPL_RUNTIME_PARENT_WATCH_H */
