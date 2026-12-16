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
 *
 * Decode contract (terminal_size_258x2): the result is a registered runtime
 * tuple of tagged ints. Native code reading a typed `(i64, i64)` as an inline
 * two-word block got its header words (kind|flags<<8 = 258, len = 2), so
 * every native TUI saw a 258x2 terminal. consumer_decode mirrors the decode in
 * std.nogc_sync_mut.tui.terminal.terminal_get_size and std.sys.terminal_console
 * and must yield the size the console API reports (80x24 when stdout is not a
 * console).
 * Prints `SELFCHECK PASSED (0 failures)` and exits 0 on success.
 */
#include <stdint.h>
#include <stdio.h>
#if defined(_WIN32)
#include <windows.h>
#else
#include <sys/ioctl.h>
#endif

#include "../runtime.h"

extern int64_t rt_terminal_get_size(void);
extern int64_t rt_tuple_get(int64_t tuple, int64_t idx);
extern int64_t rt_tuple_len(int64_t tuple);
extern int64_t rt_heap_registry_count(void);
extern int8_t rt_transient_array_scope_begin(void);
extern int8_t rt_transient_array_scope_end(void);
extern int64_t rt_rc_share_fresh_value(int64_t value);
extern int64_t rt_rc_release_value(int64_t value);
extern int64_t rt_value_unbox_int(int64_t value);

static int failures = 0;

static void check(int cond, const char* what) {
    printf("  %s %s\n", cond ? "ok  " : "FAIL", what);
    if (!cond) failures++;
}

/* The size computed without the runtime, the way runtime_terminal.c does. */
static void expected_size(int64_t* cols, int64_t* rows) {
    *cols = 80;
    *rows = 24;
#if defined(_WIN32)
    CONSOLE_SCREEN_BUFFER_INFO info;
    HANDLE output = GetStdHandle(STD_OUTPUT_HANDLE);
    if (output != INVALID_HANDLE_VALUE && output != NULL && GetConsoleScreenBufferInfo(output, &info)) {
        int64_t c = (int64_t)(info.srWindow.Right - info.srWindow.Left + 1);
        int64_t r = (int64_t)(info.srWindow.Bottom - info.srWindow.Top + 1);
        if (c > 0 && r > 0) { *cols = c; *rows = r; }
    }
#else
    struct winsize ws;
    if (ioctl(1, TIOCGWINSZ, &ws) == 0 && ws.ws_col > 0 && ws.ws_row > 0) {
        *cols = (int64_t)ws.ws_col;
        *rows = (int64_t)ws.ws_row;
    }
#endif
}

/* The Simple consumer. The language read of a typed `(i64, i64)` is the
 * inline two-word block at the untagged pointer, which is what native GetField
 * reads. When rt_tuple_get disagrees, the value is a runtime tuple and its
 * tagged slots are decoded. */
static void consumer_decode(int64_t size, int64_t* cols, int64_t* rows) {
    const int64_t* words = (const int64_t*)(uintptr_t)(size & ~(int64_t)7);
    *cols = words[0];
    *rows = words[1];
    if (rt_tuple_len(size) == 2) {
        int64_t col_word = rt_tuple_get(size, 0);
        int64_t row_word = rt_tuple_get(size, 1);
        if (col_word != *cols || row_word != *rows) {
            *cols = rt_value_unbox_int(col_word);
            *rows = rt_value_unbox_int(row_word);
        }
    }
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

    /* An rc share roots the cached tuple: handing it out again would let a
     * later release free it under the new holder. */
    int64_t rooted = rt_terminal_get_size();
    check(rt_rc_share_fresh_value(rooted) == 1, "rc share roots the cached tuple");
    int64_t while_rooted = rt_terminal_get_size();
    check(while_rooted != rooted && rt_tuple_len(while_rooted) == 2,
          "a rooted cached tuple is not handed out again");

    /* Share + release frees the cached tuple: the next call must not return
     * the dead handle. */
    check(rt_rc_share_fresh_value(while_rooted) == 1, "rc share roots the new cached tuple");
    rt_rc_release_value(while_rooted);
    check(rt_tuple_len(while_rooted) == -1, "the released tuple is freed");
    int64_t after_free = rt_terminal_get_size();
    check(rt_tuple_len(after_free) == 2 && rt_tuple_get(after_free, 0) == cols &&
          rt_tuple_get(after_free, 1) == rows,
          "after a share + release the next call returns a live tuple");
    rt_rc_release_value(rooted);

    int64_t want_cols = 0, want_rows = 0;
    expected_size(&want_cols, &want_rows);
    int64_t probe = rt_terminal_get_size();
    int64_t got_cols = 0, got_rows = 0;
    consumer_decode(probe, &got_cols, &got_rows);
    printf("  expected %lldx%lld, decoded %lldx%lld\n", (long long)want_cols,
           (long long)want_rows, (long long)got_cols, (long long)got_rows);
    check(got_cols == want_cols && got_rows == want_rows,
          "the consumer decodes the real terminal size (not 258x2)");

    printf("SELFCHECK %s (%d failures)\n", failures ? "FAILED" : "PASSED", failures);
    return failures ? 1 : 0;
}
