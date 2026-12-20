/* SIMPLE_MEM_HARDEN=1 double free AFTER quarantine eviction (todo 698).
 *
 * rt_free under HARDEN poisons a block and parks it in a 64-slot FIFO
 * quarantine ring; a second free while it is still parked is reported as a
 * double free (todo 704). Once 64 newer frees have evicted it, the block is
 * really free()d and the ring no longer knows it -- so a later second free
 * used to be reported only as a free of an "untracked pointer", with no hint
 * that the address had been an rt_alloc block freed earlier.
 *
 * This check frees a block, frees 70 more (all allocated BEFORE the first
 * free, so no rt_alloc after the eviction can reuse the evicted address),
 * then frees the first block again. It expects the process to exit with
 * RT_MEM_HARDEN_DOUBLE_FREE_EXIT (86) and a diagnostic naming a double free
 * of a block that already left the quarantine ring.
 *
 * The scenario runs in a re-executed child (the HARDEN gate is read once
 * from the environment and the report calls _Exit), so it works on both
 * POSIX and Windows without fork().
 *
 * Build + run:
 *   cc -std=gnu11 -O1 -o /tmp/rtmh \
 *      src/runtime/test/rt_mem_harden_evicted_double_free_selfcheck.c \
 *      src/runtime/runtime_memory.c && /tmp/rtmh
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(_WIN32)
#include <sys/wait.h>
#endif

extern uint8_t* rt_alloc(int64_t size);
extern void rt_free(uint8_t* ptr);

#define CHURN 70
#define HARDEN_EXIT 86

static int failures = 0;

static void check(int cond, const char* what) {
    if (cond) {
        printf("  ok   %s\n", what);
    } else {
        printf("  FAIL %s\n", what);
        failures++;
    }
}

static int child(void) {
    uint8_t* victim = rt_alloc(48);
    uint8_t* churn[CHURN];
    for (int i = 0; i < CHURN; i++) churn[i] = rt_alloc(32);
    rt_free(victim);
    for (int i = 0; i < CHURN; i++) rt_free(churn[i]);
    rt_free(victim); /* must not return */
    return 0;
}

static int run_child(const char* self, const char* log_path) {
    char cmd[4096];
#if defined(_WIN32)
    snprintf(cmd, sizeof cmd, "\"\"%s\" child 2>\"%s\"\"", self, log_path);
    return system(cmd);
#else
    snprintf(cmd, sizeof cmd, "'%s' child 2>'%s'", self, log_path);
    int status = system(cmd);
    if (status == -1 || !WIFEXITED(status)) return -1;
    return WEXITSTATUS(status);
#endif
}

int main(int argc, char** argv) {
    if (argc > 1 && strcmp(argv[1], "child") == 0) return child();

#if defined(_WIN32)
    _putenv("SIMPLE_MEM_HARDEN=1");
#else
    setenv("SIMPLE_MEM_HARDEN", "1", 1);
#endif
    char log_path[4096];
    snprintf(log_path, sizeof log_path, "%s.stderr.txt", argv[0]);

    printf("rt_mem_harden_evicted_double_free_selfcheck\n");
    int rc = run_child(argv[0], log_path);
    check(rc == HARDEN_EXIT, "evicted double free exits RT_MEM_HARDEN_DOUBLE_FREE_EXIT (86)");

    char text[2048] = {0};
    FILE* f = fopen(log_path, "rb");
    if (f) {
        size_t n = fread(text, 1, sizeof text - 1, f);
        text[n] = '\0';
        fclose(f);
    }
    printf("  child stderr: %s", text[0] ? text : "(empty)\n");
    check(strstr(text, "double free") != NULL, "diagnostic names a double free");
    check(strstr(text, "left the quarantine ring") != NULL,
          "diagnostic says the block already left the quarantine ring");
    remove(log_path);

    printf("SELFCHECK %s (%d failures)\n", failures == 0 ? "PASSED" : "FAILED", failures);
    return failures == 0 ? 0 : 1;
}
