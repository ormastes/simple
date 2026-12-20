/* SIMPLE_MEM_HARDEN=1 must make a double free, and a free or realloc of a
 * pointer rt_alloc never produced, LOUD (todo 704).
 *
 * The harden quarantine keeps freed blocks in a ring. It used to refuse a
 * second free of a block it still held as a silent no-op, so hardened runs
 * could not see double frees: PR #13451's fixtures aborted with glibc's
 * "double free detected in tcache 2" without HARDEN and passed with it.
 *
 * Each case forks: the child enables HARDEN before its first rt_alloc (the
 * gate is read once and cached), then frees. The parent asserts the child's
 * exit status and its stderr text.
 *
 * Build:
 *   clang -g -DSIMPLE_RUNTIME_MEMORY_TESTING -I src/runtime \
 *     test/01_unit/runtime/runtime_memory_harden_double_free_test.c \
 *     src/runtime/runtime_memory.c -lpthread
 */
#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: harden double-free test forks; POSIX only"); return 0; }
#else
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

uint8_t* rt_alloc(int64_t size);
void rt_free(void* ptr);
void* rt_realloc(void* ptr, int64_t size);
int64_t rt_mem_harden_check_native(void);

/* A pointer rt_alloc never produced. Its "header" word (ptr - 8) holds a
 * plausible size, so an unchecked harden free would poison 8 bytes, push
 * ptr - 8 into the quarantine and later free() an address malloc never
 * returned -- silent heap corruption instead of a report. */
static uint8_t* foreign_pointer(void) {
    static size_t storage[8];
    storage[1] = 8;
    return (uint8_t*)&storage[2];
}

static void foreign_free_body(void) {
    rt_free(foreign_pointer()); /* must not return */
}

static void foreign_realloc_body(void) {
    (void)rt_realloc(foreign_pointer(), 32); /* must not return */
}

#define EXPECTED_EXIT 86 /* RT_MEM_HARDEN_DOUBLE_FREE_EXIT */

static int failures = 0;

static void check(int ok, const char* what) {
    printf("  %s %s\n", ok ? "ok  " : "FAIL", what);
    if (!ok) failures++;
}

/* Runs `body` in a HARDEN child with stderr captured; returns the raw wait
 * status and copies stderr into `err`. */
static int run_child(void (*body)(void), char* err, size_t err_cap) {
    int fds[2];
    if (pipe(fds) != 0) return -1;
    fflush(stdout);
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        close(fds[0]);
        dup2(fds[1], 2);
        setenv("SIMPLE_MEM_HARDEN", "1", 1);
        body();
        _exit(0);
    }
    close(fds[1]);
    size_t n = 0;
    ssize_t r;
    while (n + 1 < err_cap && (r = read(fds[0], err + n, err_cap - 1 - n)) > 0) n += (size_t)r;
    err[n] = '\0';
    close(fds[0]);
    int status = 0;
    waitpid(pid, &status, 0);
    return status;
}

static void double_free_body(void) {
    uint8_t* p = rt_alloc(24);
    rt_free(p);
    rt_free(p); /* must not return */
}

static void single_free_body(void) {
    /* Normal HARDEN behaviour stays: poison + quarantine, no tamper. */
    uint8_t* p = rt_alloc(32);
    memset(p, 0x11, 32);
    rt_free(p);
    if (rt_mem_harden_check_native() != 0) _exit(3);
    uint8_t* q = rt_alloc(16);
    rt_free(q);
    _exit(0);
}

int main(void) {
    char err[4096];

    int st = run_child(double_free_body, err, sizeof(err));
    check(WIFEXITED(st) && WEXITSTATUS(st) == EXPECTED_EXIT,
          "double free of a quarantined block exits with the harden double-free code");
    check(strstr(err, "SIMPLE_MEM_HARDEN: double free") != NULL,
          "diagnostic names the double free");
    check(strstr(err, "0x") != NULL, "diagnostic carries the block address");
    if (failures) {
        printf("  child status=0x%x stderr=<<%s>>\n", st, err);
    }

    st = run_child(foreign_free_body, err, sizeof(err));
    check(WIFEXITED(st) && WEXITSTATUS(st) == EXPECTED_EXIT,
          "free of a pointer rt_alloc never produced exits with the harden code");
    check(strstr(err, "SIMPLE_MEM_HARDEN: rt_free of untracked pointer 0x") != NULL,
          "untracked free diagnostic names the pointer");
    if (failures) printf("  child status=0x%x stderr=<<%s>>\n", st, err);

    st = run_child(foreign_realloc_body, err, sizeof(err));
    check(WIFEXITED(st) && WEXITSTATUS(st) == EXPECTED_EXIT,
          "realloc of a pointer rt_alloc never produced exits with the harden code");
    check(strstr(err, "SIMPLE_MEM_HARDEN: rt_realloc of untracked pointer 0x") != NULL,
          "untracked realloc diagnostic names the pointer");
    if (failures) printf("  child status=0x%x stderr=<<%s>>\n", st, err);

    st = run_child(single_free_body, err, sizeof(err));
    check(WIFEXITED(st) && WEXITSTATUS(st) == 0,
          "single frees under HARDEN stay quiet and untampered");
    check(err[0] == '\0', "single frees print nothing");

    if (failures) {
        printf("SELFCHECK FAILED (%d failures)\n", failures);
        return 1;
    }
    printf("SELFCHECK PASSED (0 failures)\n");
    return 0;
}
#endif
