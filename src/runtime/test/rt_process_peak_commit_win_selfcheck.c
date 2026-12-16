/* Windows regression test for rt_process_last_child_peak_commit_kib()
 * against src/runtime/runtime_process.c.
 *
 * Verifies:
 *   1. Before any child reap, rt_process_last_child_peak_commit_kib() == -1.
 *   2. rt_process_wait() on invalid pid or timeout (-2) returns -1 / -2 and
 *      does not fabricate a positive peak commit.
 *   3. After rt_process_spawn_async_owned_windows() + rt_process_wait() reaps
 *      a child that commits private memory via VirtualAlloc(MEM_COMMIT),
 *      rt_process_last_child_peak_commit_kib() reports PeakPagefileUsage KiB
 *      >= committed MiB * 1024.
 *   4. Missing-executable / invalid-command capture resets the thread-local
 *      peak commit back to -1.
 *   5. rt_process_run_bounded() capture path also captures positive
 *      PeakPagefileUsage KiB >= committed MiB * 1024.
 */
#if !defined(_WIN32)
#include <stdio.h>
int main(void) {
    puts("rt_process_peak_commit_win_selfcheck: SKIP (requires Windows)");
    return 77;
}
#else
#include "runtime.h"
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void __simple_runtime_init(void);
extern int64_t rt_process_spawn_async_owned_windows(const char* cmd, const char** args, int64_t count);
extern int64_t rt_process_wait(int64_t pid, int64_t timeout_ms);

static int failures = 0;
#define CHECK(cond) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
        ++failures; \
    } \
} while (0)

static int run_child_alloc(int alloc_mib, int sleep_ms, int exit_code) {
    if (sleep_ms > 0) {
        Sleep((DWORD)sleep_ms);
    }
    if (alloc_mib > 0) {
        size_t bytes = (size_t)alloc_mib * 1024ULL * 1024ULL;
        volatile unsigned char* buf = (volatile unsigned char*)VirtualAlloc(
            NULL, bytes, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
        if (!buf) {
            return 95;
        }
        for (size_t off = 0; off < bytes; off += 4096) {
            buf[off] = (unsigned char)((off >> 12) & 0xFF);
        }
        VirtualFree((void*)buf, 0, MEM_RELEASE);
    }
    return exit_code;
}

int main(int argc, char** argv) {
    if (argc == 5 && strcmp(argv[1], "--child-alloc") == 0) {
        int alloc_mib = atoi(argv[2]);
        int sleep_ms = atoi(argv[3]);
        int exit_code = atoi(argv[4]);
        return run_child_alloc(alloc_mib, sleep_ms, exit_code);
    }

    __simple_runtime_init();

    /* 1. Initial state before any child reap is -1. */
    CHECK(rt_process_last_child_peak_commit_kib() == -1);

    /* 2. Invalid pids return -1 and keep peak commit at -1. */
    CHECK(rt_process_wait(0, 10) == -1);
    CHECK(rt_process_last_child_peak_commit_kib() == -1);
    CHECK(rt_process_wait(-99, 10) == -1);
    CHECK(rt_process_last_child_peak_commit_kib() == -1);

    /* 3. Async spawn + timeout (-2) preserves -1; subsequent reap records PeakPagefileUsage KiB. */
    const char* async_args[4] = {"--child-alloc", "24", "400", "42"};
    int64_t pid = rt_process_spawn_async_owned_windows(argv[0], async_args, 4);
    CHECK(pid > 0);
    if (pid > 0) {
        int64_t poll_rc = rt_process_wait(pid, 10);
        if (poll_rc == -2) {
            CHECK(rt_process_last_child_peak_commit_kib() == -1);
            poll_rc = rt_process_wait(pid, 15000);
        }
        CHECK(poll_rc == 42);
        int64_t commit_kib = rt_process_last_child_peak_commit_kib();
        int64_t rss_kib = rt_process_last_child_peak_rss_kib();
        printf("async_reap: commit_kib=%lld rss_kib=%lld\n",
               (long long)commit_kib, (long long)rss_kib);
        CHECK(commit_kib >= 24LL * 1024LL);
        CHECK(rss_kib > 0);
    }

    /* 4. Missing executable error path resets last_child_peak_commit_kib to -1. */
    {
        const char* missing = "C:\\nonexistent_simple_peak_commit_probe_xyz.exe";
        SplArray* empty_args = rt_array_new(0);
        int64_t val_res = rt_process_run_timeout(missing, strlen(missing), empty_args, 3000);
        SplArray* res = (SplArray*)(uintptr_t)val_res;
        CHECK(res != NULL);
        if (res) {
            int64_t code = rt_value_as_int(rt_array_get(res, 2));
            CHECK(code == -1);
        }
        CHECK(rt_process_last_child_peak_commit_kib() == -1);
    }

    /* 5. Bounded capture path records positive PeakPagefileUsage KiB. */
    {
        SplArray* cap_args = rt_array_new(4);
        rt_array_push(cap_args, rt_string_new((const uint8_t*)"--child-alloc", 13));
        rt_array_push(cap_args, rt_string_new((const uint8_t*)"16", 2));
        rt_array_push(cap_args, rt_string_new((const uint8_t*)"0", 1));
        rt_array_push(cap_args, rt_string_new((const uint8_t*)"17", 2));
        SplArray* res = rt_process_run_bounded(argv[0], strlen(argv[0]), cap_args, 15000, 4096);
        CHECK(res != NULL);
        if (res) {
            int64_t code = rt_value_as_int(rt_array_get(res, 2));
            CHECK(code == 17);
        }
        int64_t commit_kib = rt_process_last_child_peak_commit_kib();
        printf("bounded_capture: commit_kib=%lld\n", (long long)commit_kib);
        CHECK(commit_kib >= 16LL * 1024LL);
    }

    /* 6. Empty command error path resets last_child_peak_commit_kib to -1. */
    {
        SplArray* empty_args = rt_array_new(0);
        int64_t val_res = rt_process_run_timeout("", 0, empty_args, 1000);
        SplArray* res = (SplArray*)(uintptr_t)val_res;
        CHECK(res != NULL);
        if (res) {
            int64_t code = rt_value_as_int(rt_array_get(res, 2));
            CHECK(code == -1);
        }
        CHECK(rt_process_last_child_peak_commit_kib() == -1);
    }

    if (failures > 0) {
        fprintf(stderr, "FAIL: %d check(s) failed\n", failures);
        return 1;
    }
    puts("PASS: rt_process_last_child_peak_commit_kib Windows PeakPagefileUsage + -1 error/timeout");
    return 0;
}
#endif
