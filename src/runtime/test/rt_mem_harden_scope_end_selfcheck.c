/* SIMPLE_MEM_HARDEN=1 names the end of a memory scope.
 *
 * Every scope that is begun is ended on every path; what outlives it is
 * promoted before the end. A raw block or a list that was not promoted and is
 * used after the end stops the program (exit 86), and the message says that a
 * scope end freed it. An ordinary double free keeps its own message, and a
 * promoted list stays usable. An address that is in use again is no longer the
 * scope's: a text or a new list there is not reported.
 *
 * The cases run in a re-executed child, as the gate is read once from the
 * environment and the report calls _Exit.
 *
 *   sh scripts/check/check-c-runtime-selfchecks.shs --filter rt_mem_harden_scope_end_selfcheck
 */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../runtime.h"

#if !defined(_WIN32)
#include <sys/wait.h>
#endif

#define CHURN 70
static int failures = 0;

static int64_t list_of_one(void) {
    SplArray* list = rt_array_new(1);
    rt_array_push(list, (int64_t)(5 << 3));
    return (int64_t)(uintptr_t)list | 1;
}

/* A new object at the address of the freed `list`: a text, else a list. */
static int64_t at_same_address(int64_t list, int text) {
    static const char letters[] = "0123456789012345678901234567890123456789012345678901234567890123";
    for (int i = 0; i < 4096; i++) {
        const int64_t fresh = text ? rt_string_new((const uint8_t*)letters, i % 64) : list_of_one();
        if ((fresh | 1) == list) return list;
    }
    fprintf(stderr, "the allocator did not use the address again\n");
    return 0;
}

static int child(const char* name) {
    uint8_t* churn[CHURN];
    for (int i = 0; i < CHURN; i++) churn[i] = rt_alloc(32);
    uint8_t* older = rt_alloc(48);
    if (!rt_transient_array_scope_begin()) return 1;
    uint8_t* block = rt_alloc(48);
    /* calloc does not look into glibc's thread cache: more freed lists on both
     * sides fill that, and a new list can get the address of this one. */
    const int around = strcmp(name, "reused_list") == 0 ? 16 : 0;
    for (int i = 0; i < around; i++) (void)list_of_one();
    int64_t list = list_of_one();
    for (int i = 0; i < around; i++) (void)list_of_one();
    if (strcmp(name, "promoted") == 0) {
        if (!rt_transient_array_scope_pause() || !rt_transient_heap_promote(list)) return 2;
    }
    if (!rt_transient_array_scope_end()) return 3;
    if (strcmp(name, "block") == 0) rt_free(block);
    if (strcmp(name, "block_later") == 0) {
        for (int i = 0; i < CHURN; i++) rt_free(churn[i]);
        rt_free(block);
    }
    if (strcmp(name, "list_read") == 0) (void)rt_array_len((SplArray*)(uintptr_t)list);
    if (strcmp(name, "list_free") == 0) rt_array_free((SplArray*)(uintptr_t)list);
    if (strcmp(name, "promoted") == 0) return rt_array_len((SplArray*)(uintptr_t)list) == 1 ? 0 : 4;
    if (strcmp(name, "reused_text") == 0 || strcmp(name, "reused_list") == 0) {
        const int64_t fresh = at_same_address(list, strcmp(name, "reused_text") == 0);
#if defined(__GLIBC__)
        if (!fresh) return 5;
#endif
        rt_array_free((SplArray*)(uintptr_t)fresh);
        if (strcmp(name, "reused_list") == 0) rt_array_free((SplArray*)(uintptr_t)fresh);
    }
    if (strcmp(name, "ordinary") == 0) {
        rt_free(older);
        rt_free(older);
    }
    return 0;
}

static void expect(const char* self, const char* name, int code, const char* part, const char* absent) {
    char log_path[2048], cmd[4096], text[2048] = {0};
    snprintf(log_path, sizeof log_path, "%s.%s.txt", self, name);
#if defined(_WIN32)
    snprintf(cmd, sizeof cmd, "\"\"%s\" %s 2>\"%s\"\"", self, name, log_path);
    int rc = system(cmd);
#else
    snprintf(cmd, sizeof cmd, "'%s' %s 2>'%s'", self, name, log_path);
    int status = system(cmd);
    int rc = status != -1 && WIFEXITED(status) ? WEXITSTATUS(status) : -1;
#endif
    FILE* f = fopen(log_path, "rb");
    if (f) {
        text[fread(text, 1, sizeof text - 1, f)] = '\0';
        fclose(f);
    }
    remove(log_path);
    int ok = rc == code && (!part || strstr(text, part)) && (!absent || !strstr(text, absent));
    printf("  %s %s: exit %d (want %d) %s", ok ? "ok  " : "FAIL", name, rc, code, text[0] ? text : "\n");
    if (!ok) failures++;
}

int main(int argc, char** argv) {
    if (argc > 1) return child(argv[1]);
#if defined(_WIN32)
    _putenv("SIMPLE_MEM_HARDEN=1");
#else
    setenv("SIMPLE_MEM_HARDEN", "1", 1);
#endif
    const char* scope_end = "freed by the end of a memory scope; promote it before the end";
    expect(argv[0], "block", 86, scope_end, NULL);
    expect(argv[0], "block_later", 86, scope_end, NULL);
    expect(argv[0], "list_read", 86, scope_end, "ABI mismatch");
    expect(argv[0], "list_free", 86, scope_end, NULL);
    expect(argv[0], "promoted", 0, NULL, "scope");
    expect(argv[0], "reused_text", 0, NULL, "scope");
    expect(argv[0], "reused_list", 0, NULL, "scope");
    expect(argv[0], "ordinary", 86, "double free", "memory scope");
    printf("SELFCHECK %s (%d failures)\n", failures == 0 ? "PASSED" : "FAILED", failures);
    return failures == 0 ? 0 : 1;
}
