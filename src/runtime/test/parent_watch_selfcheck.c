/* Selfcheck for src/runtime/platform/runtime_parent_watch.h (rt_getppid,
 * rt_parent_watchdog_start). Standalone: includes the header directly.
 *
 *   clang -o parent_watch_selfcheck src/runtime/test/parent_watch_selfcheck.c   (Windows / POSIX)
 *   ./parent_watch_selfcheck            -> prints "PASS parent_watch_selfcheck", exit 0
 *
 * End to end: main spawns MID, MID spawns LEAF; LEAF arms the watchdog on MID
 * and sleeps 30 s; MID reports LEAF's pid and exits. LEAF must be gone within
 * 5 s — the orphaned simple-mcp shape (bug 2026-12-16_orphaned_simple_mcp_*).
 */
#include "../platform/runtime_parent_watch.h"
#include <stdlib.h>
#include <string.h>

static int failures = 0;
#define CHECK(c, msg) do { if (!(c)) { fprintf(stderr, "FAIL %s\n", msg); failures++; } } while (0)

#if defined(_WIN32)
static int64_t self_pid(void) { return (int64_t)GetCurrentProcessId(); }

static HANDLE spawn_self(const char* mode, HANDLE out_write) {
    char exe[MAX_PATH];
    char cmd[MAX_PATH + 32];
    GetModuleFileNameA(NULL, exe, MAX_PATH);
    snprintf(cmd, sizeof(cmd), "\"%s\" %s", exe, mode);
    STARTUPINFOA si; PROCESS_INFORMATION pi;
    memset(&si, 0, sizeof(si)); si.cb = sizeof(si);
    if (out_write) {
        si.dwFlags = STARTF_USESTDHANDLES;
        si.hStdOutput = out_write;
        si.hStdError = GetStdHandle(STD_ERROR_HANDLE);
        si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);
    }
    if (!CreateProcessA(NULL, cmd, NULL, NULL, TRUE, 0, NULL, NULL, &si, &pi)) return NULL;
    CloseHandle(pi.hThread);
    return pi.hProcess;
}

static int run_leaf(void) {
    int64_t ppid = rt_getppid();
    if (rt_parent_watchdog_start(ppid, 100) != 1) return 3;
    Sleep(30000);
    return 4; /* watchdog did not fire */
}

static int run_mid(void) {
    HANDLE leaf = spawn_self("leaf", NULL);
    if (!leaf) return 5;
    printf("%lu\n", (unsigned long)GetProcessId(leaf));
    fflush(stdout);
    Sleep(300); /* let LEAF arm its watchdog while MID is alive */
    return 0;   /* MID exits; LEAF is now an orphan */
}

static void end_to_end(void) {
    SECURITY_ATTRIBUTES sa = { sizeof(sa), NULL, TRUE };
    HANDLE r, w;
    CHECK(CreatePipe(&r, &w, &sa, 0), "CreatePipe");
    HANDLE mid = spawn_self("mid", w);
    CHECK(mid != NULL, "spawn mid");
    if (!mid) return;
    CloseHandle(w);
    char buf[64] = {0}; DWORD n = 0;
    ReadFile(r, buf, sizeof(buf) - 1, &n, NULL);
    CloseHandle(r);
    WaitForSingleObject(mid, 10000);
    CloseHandle(mid);
    DWORD leaf_pid = (DWORD)strtoul(buf, NULL, 10);
    CHECK(leaf_pid != 0, "mid reported leaf pid");
    HANDLE leaf = OpenProcess(SYNCHRONIZE | PROCESS_QUERY_LIMITED_INFORMATION, FALSE, leaf_pid);
    if (!leaf) return; /* already gone: pass */
    DWORD wr = WaitForSingleObject(leaf, 5000);
    DWORD code = 99;
    GetExitCodeProcess(leaf, &code);
    CHECK(wr == WAIT_OBJECT_0, "orphaned leaf exited within 5 s");
    CHECK(code == 0, "orphaned leaf exit code 0 (watchdog, not timeout)");
    if (wr != WAIT_OBJECT_0) TerminateProcess(leaf, 1);
    CloseHandle(leaf);
}
#else
#include <signal.h>
#include <sys/wait.h>
static int64_t self_pid(void) { return (int64_t)getpid(); }

static void end_to_end(void) {
    int fds[2];
    CHECK(pipe(fds) == 0, "pipe");
    pid_t mid = fork();
    if (mid == 0) {
        pid_t leaf = fork();
        if (leaf == 0) {
            close(fds[0]); close(fds[1]);
            if (rt_parent_watchdog_start(rt_getppid(), 100) != 1) _exit(3);
            sleep(30);
            _exit(4);
        }
        long v = (long)leaf;
        (void)!write(fds[1], &v, sizeof(v));
        usleep(300000);
        _exit(0);
    }
    close(fds[1]);
    long leaf = 0;
    (void)!read(fds[0], &leaf, sizeof(leaf));
    close(fds[0]);
    waitpid(mid, NULL, 0);
    CHECK(leaf > 0, "mid reported leaf pid");
    int gone = 0;
    for (int i = 0; i < 50 && leaf > 0; i++) {
        if (kill((pid_t)leaf, 0) != 0) { gone = 1; break; }
        usleep(100000);
    }
    CHECK(gone, "orphaned leaf exited within 5 s");
    if (!gone && leaf > 0) kill((pid_t)leaf, SIGKILL);
}
#endif

int main(int argc, char** argv) {
#if defined(_WIN32)
    if (argc > 1 && strcmp(argv[1], "leaf") == 0) return run_leaf();
    if (argc > 1 && strcmp(argv[1], "mid") == 0) return run_mid();
#else
    (void)argc; (void)argv;
#endif
    int64_t ppid = rt_getppid();
    CHECK(ppid > 0, "rt_getppid > 0");
    CHECK(ppid != self_pid(), "rt_getppid != own pid");
    CHECK(rt_parent_watchdog_start(0, 100) == 0, "ppid 0 -> not started");
    CHECK(rt_parent_watchdog_start(-5, 100) == 0, "negative ppid -> not started");
#if defined(_WIN32)
    CHECK(rt_parent_watchdog_start(0x7FFFFFF0, 100) == -1, "nonexistent ppid -> gone");
#else
    CHECK(rt_parent_watchdog_start(ppid + 100000, 100) == -1, "foreign ppid -> gone");
#endif
    end_to_end();
    CHECK(rt_parent_watchdog_start(ppid, 1000) == 1, "live parent -> started");
    CHECK(rt_parent_watchdog_start(ppid, 1000) == 1, "idempotent second start");
    if (failures) { fprintf(stderr, "FAIL parent_watch_selfcheck (%d)\n", failures); return 1; }
    printf("PASS parent_watch_selfcheck\n");
    return 0;
}
