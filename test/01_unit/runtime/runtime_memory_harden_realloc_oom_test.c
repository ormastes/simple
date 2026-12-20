/* SIMPLE_MEM_HARDEN=1: an OOM while rt_realloc re-registers the new block
 * must not be reported as an "untracked pointer" (follow-up to todo 704).
 *
 * rt_realloc's transient re-registration erases `next` and then registers
 * it again; when that registration fails (the transient table cannot grow),
 * `next` is released. It used to be released through rt_free, whose HARDEN
 * membership check no longer finds the just-erased block, so a plain OOM
 * exited 86 as if `next` were a foreign pointer.
 *
 * Registry OOM is injected without a production hook: this file includes
 * runtime_memory.c as its own translation unit with `calloc` renamed, and
 * fails only the transient-table growth allocation while armed. The table
 * is filled to the exact level where rt_alloc(next) still fits but the
 * re-registration after the erase must grow (cap 256, grow at 7/10 load).
 *
 * Build (standalone -- it already contains runtime_memory.c):
 *   clang -g -DSIMPLE_RUNTIME_MEMORY_TESTING -I src/runtime \
 *     test/01_unit/runtime/runtime_memory_harden_realloc_oom_test.c -lpthread
 */
#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: harden realloc OOM test forks; POSIX only"); return 0; }
#else
#include <stddef.h>
#include <stdlib.h>

void* rt_test_calloc(size_t count, size_t size);
#define calloc rt_test_calloc
#include "../../../src/runtime/runtime_memory.c"
#undef calloc

#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static int rt_test_fail_table_growth = 0;

void* rt_test_calloc(size_t count, size_t size) {
    if (rt_test_fail_table_growth && size == sizeof(RtTransientRawAlloc) && count >= 256) {
        return NULL;
    }
    return calloc(count, size);
}

static int failures = 0;

static void check(int ok, const char* what) {
    printf("  %s %s\n", ok ? "ok  " : "FAIL", what);
    if (!ok) failures++;
}

static void realloc_oom_body(void) {
    if (!rt_transient_raw_scope_begin()) _exit(3);
    /* 178 live transient entries: rt_alloc(next) is entry 179 and fits
     * ((178+1)*10 < 256*7); its re-registration after the erase needs
     * (179+1)*10 >= 256*7 and therefore a table growth. */
    uint8_t* p = rt_alloc(16);
    if (!p) _exit(4);
    for (int i = 1; i < 178; i++) {
        if (!rt_alloc(16)) _exit(5);
    }
    if (rt_transient_raw_cap != 256 || rt_transient_raw_len + rt_transient_raw_tombs != 178) _exit(6);
    rt_test_fail_table_growth = 1;
    void* q = rt_realloc(p, 64);
    rt_test_fail_table_growth = 0;
    if (q != NULL) _exit(7);            /* the OOM must surface as NULL */
    if (!rt_mem_raw_tracked(p)) _exit(8); /* the original stays live */
    _exit(0);
}

int main(void) {
    int fds[2];
    if (pipe(fds) != 0) return 2;
    fflush(stdout);
    pid_t pid = fork();
    if (pid < 0) return 2;
    if (pid == 0) {
        close(fds[0]);
        dup2(fds[1], 2);
        setenv("SIMPLE_MEM_HARDEN", "1", 1);
        realloc_oom_body();
    }
    close(fds[1]);
    char err[4096];
    size_t n = 0;
    ssize_t r;
    while (n + 1 < sizeof(err) && (r = read(fds[0], err + n, sizeof(err) - 1 - n)) > 0) n += (size_t)r;
    err[n] = '\0';
    close(fds[0]);
    int st = 0;
    waitpid(pid, &st, 0);

    check(WIFEXITED(st) && WEXITSTATUS(st) == 0,
          "registry OOM in rt_realloc returns NULL and keeps the original block");
    check(strstr(err, "untracked pointer") == NULL,
          "registry OOM is not reported as an untracked pointer");
    if (failures) printf("  child status=0x%x stderr=<<%s>>\n", st, err);

    if (failures) {
        printf("SELFCHECK FAILED (%d failures)\n", failures);
        return 1;
    }
    printf("SELFCHECK PASSED (0 failures)\n");
    return 0;
}
#endif
