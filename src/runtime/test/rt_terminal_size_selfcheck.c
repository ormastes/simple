/* Self-check: rt_terminal_get_size must not allocate a new runtime tuple on
 * every call (caret_cs_jit_lane_never_frees_rss_growth_2026-11-14, idle
 * table row `rt_tuple_new`: `cs` polls the terminal size every 50 ms and
 * nothing in compiled code frees the Foreign-origin tuple).
 *
 * Build + run (clang only). Verified on Windows x86_64 with llvm-mingw clang:
 * link this file with every runtime source native-build links (runtime_native,
 * runtime_terminal, runtime_memory, runtime_dynload, ... -- the C source list
 * of runtime_compiler.spl) and the same Windows libraries, plus
 *   -std=gnu11 -O1 -Isrc/runtime -Isrc/runtime/platform
 *   -DSIMPLE_RUNTIME_MEMORY_OWNER=1 -DSIMPLE_CORE_C_STANDALONE=1
 *   -DSIMPLE_RUNTIME_DYNLOAD_OWNER=1
 * Linking only runtime_native.c + runtime_terminal.c leaves symbols undefined.
 * Prints `SELFCHECK PASSED (0 failures)` and exits 0 on success.
 */
#include <stdint.h>
#include <stdio.h>

#include "../runtime.h"

extern int64_t rt_terminal_get_size(void);
extern int64_t rt_tuple_get(int64_t tuple, int64_t idx);
extern int64_t rt_tuple_len(int64_t tuple);
extern int64_t rt_heap_registry_count(void);
extern int8_t rt_transient_array_scope_begin(void);
extern int8_t rt_transient_array_scope_end(void);

static int failures = 0;

static void check(int cond, const char* what) {
    printf("  %s %s\n", cond ? "ok  " : "FAIL", what);
    if (!cond) failures++;
}

int main(void) {
    /* A tuple born inside a transient scope is reclaimed at scope end, so it
     * must not become the cached tuple: the next call outside the scope must
     * still return a live, registered tuple (rt_tuple_len checks the registry
     * and answers -1 for a freed one). */
    int8_t began = rt_transient_array_scope_begin();
    check(began == 1, "transient scope begins");
    if (began) {
        int64_t scoped = rt_terminal_get_size();
        check(rt_tuple_len(scoped) == 2, "scoped call returns a 2-tuple");
        rt_transient_array_scope_end();
    }

    int64_t first = rt_terminal_get_size();
    check(first != 0 && rt_tuple_len(first) == 2, "first call after the scope returns a live 2-tuple");
    int64_t cols = rt_tuple_get(first, 0);
    int64_t rows = rt_tuple_get(first, 1);

    int64_t before = rt_heap_registry_count();
    int same = 1;
    for (int i = 0; i < 10000; i++) {
        int64_t t = rt_terminal_get_size();
        if (t != first || rt_tuple_get(t, 0) != cols || rt_tuple_get(t, 1) != rows) same = 0;
    }
    int64_t after = rt_heap_registry_count();
    printf("  registry before=%lld after=%lld\n", (long long)before, (long long)after);
    check(same, "an unchanged size returns the same tuple");
    check(after - before < 16, "10000 calls do not grow the heap registry");

    printf("SELFCHECK %s (%d failures)\n", failures ? "FAILED" : "PASSED", failures);
    return failures ? 1 : 0;
}
