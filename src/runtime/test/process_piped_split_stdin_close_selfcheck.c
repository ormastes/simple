/* Run from repository root (POSIX/macOS):
 * cc -std=gnu11 -O2 -Wall -Wextra -Werror -pthread -Isrc/runtime \
 *   src/runtime/test/process_piped_split_stdin_close_selfcheck.c \
 *   -o tmp/process_piped_split_stdin_close_selfcheck
 * ./tmp/process_piped_split_stdin_close_selfcheck
 */
#if defined(_WIN32)
#include <stdio.h>
int main(void) {
    puts("process_piped_split_stdin_close_selfcheck: SKIP (requires POSIX)");
    return 77;
}
#else
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#define _DARWIN_C_SOURCE
#include "../runtime_process.c"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct TestStr {
    int64_t len;
    char* data;
} TestStr;

SplArray* rt_array_new(int64_t capacity) {
    SplArray* a = calloc(1, sizeof(*a));
    assert(a);
    a->cap = capacity > 0 ? capacity : 1;
    a->items = calloc((size_t)a->cap, sizeof(*a->items));
    assert(a->items);
    return a;
}
int64_t rt_array_len(SplArray* a) { return a ? a->len : -1; }
int64_t rt_array_get(SplArray* a, int64_t i) {
    if (!a || i < 0 || i >= a->len) return 0;
    if (a->cap == -99) return (int64_t)((const uint8_t*)a->items)[i];
    return a->items[i].as_int;
}
int8_t rt_array_set(SplArray* a, int64_t i, int64_t value) {
    if (!a || a->cap == -99 || i < 0 || i >= a->len) return 0;
    a->items[i].as_int = value;
    return 1;
}
int8_t rt_array_push(SplArray* a, int64_t value) {
    if (!a || a->cap == -99 || a->len >= a->cap) return 0;
    a->items[a->len++].as_int = value;
    return 1;
}
void rt_array_free(SplArray* a) {
    if (a) { free(a->items); free(a); }
}
int64_t rt_array_get_text(SplArray* a, int64_t i) { (void)a; (void)i; return 0; }
int64_t rt_value_int(int64_t value) { return value; }
int64_t rt_value_as_int(int64_t value) { return value; }
int8_t rt_value_is_int(int64_t value) { (void)value; return 1; }
int64_t rt_value_bool(int64_t value) { return value ? 1 : 0; }
int64_t rt_tuple_new(int64_t len) { return (int64_t)(uintptr_t)rt_array_new(len); }
int8_t rt_tuple_set(int64_t t, int64_t i, int64_t v) { return rt_array_set((SplArray*)(uintptr_t)t, i, v); }
int64_t rt_string_new(const uint8_t* bytes, uint64_t length) {
    TestStr* s = calloc(1, sizeof(*s));
    assert(s);
    s->len = (int64_t)length;
    s->data = calloc(1, (size_t)length + 1);
    assert(s->data);
    if (length > 0 && bytes) memcpy(s->data, bytes, (size_t)length);
    return (int64_t)(uintptr_t)s;
}
const uint8_t* rt_string_data(int64_t value) {
    TestStr* s = (TestStr*)(uintptr_t)value;
    return s ? (const uint8_t*)s->data : NULL;
}
int64_t rt_string_len(int64_t value) {
    TestStr* s = (TestStr*)(uintptr_t)value;
    return s ? s->len : -1;
}
int64_t rt_array_bytes_basis_len(SplArray* a) { return (a && a->cap == -99) ? a->len : -1; }
int64_t rt_array_bytes_basis_ptr(SplArray* a) { return (a && a->cap == -99) ? (int64_t)(uintptr_t)a->items : 0; }
SplArray* rt_byte_array_new(uint64_t cap) { return rt_array_new((int64_t)cap); }
SplArray* rt_byte_array_new_len(uint64_t len) {
    SplArray* a = calloc(1, sizeof(*a));
    assert(a);
    a->cap = -99;
    a->len = (int64_t)len;
    a->items = calloc(len > 0 ? (size_t)len : 1, 1);
    assert(a->items);
    return a;
}
int8_t rt_byte_array_push(SplArray* a, uint8_t b) { return rt_array_push(a, (int64_t)b); }

/* Unused fork-pool symbols referenced by non-piped functions in runtime_process.c */
int64_t rt_fork_child_setup(void) { return -1; }
void rt_fork_child_exit(int64_t exit_code) { _exit((int)exit_code); }
int64_t rt_fork_parent_wait(int64_t p, int64_t t) { (void)p; (void)t; return -1; }
int64_t rt_fork_parent_wait_bounded(int64_t p, int64_t t, uint64_t m) { (void)p; (void)t; (void)m; return -1; }
const char* rt_fork_parent_stdout(void) { return ""; }
const char* rt_fork_parent_stderr(void) { return ""; }
bool rt_fork_parent_timed_out(void) { return false; }
bool rt_fork_parent_signaled(void) { return false; }
int64_t rt_fork_parent_peak_rss_bytes(void) { return -1; }
int64_t rt_fork_parent_user_cpu_micros(void) { return -1; }
int64_t rt_fork_parent_system_cpu_micros(void) { return -1; }
int64_t simple_fork_child_setup_capture_v2(int64_t e, int sp[2]) { (void)e; (void)sp; return -1; }
int64_t simple_fork_parent_wait_bounded_bytes(int64_t p, int64_t t, uint64_t m) { (void)p; (void)t; (void)m; return -1; }
void simple_fork_parent_capture_lengths(uint64_t* o, uint64_t* e) { if (o) *o = 0; if (e) *e = 0; }
int64_t simple_fork_parent_capture_flags_v1(void) { return 0; }
void simple_fork_parent_capture_release_v1(void) {}
int simple_process_launch_admission_check_v1(int64_t e) { (void)e; return -1; }
int64_t rt_child_set_pdeathsig(int32_t signo) {
#if defined(__linux__)
    return prctl(PR_SET_PDEATHSIG, signo) == 0 ? 0 : -errno;
#else
    (void)signo;
    return RT_PTREE_UNSUPPORTED;
#endif
}
int simple_local_unix_origin_v1(void) { return 0; }

static void pause_ms(void) {
    struct timespec ts = {0, 1000000};
    nanosleep(&ts, NULL);
}

int main(void) {
    /* Non-split children keep stderr unpiped (-3 on wait_readable stream 2). */
    SplArray* legacy_args = rt_array_new(2);
    assert(rt_array_push(legacy_args, rt_string_new((const uint8_t*)"-c", 2)));
    assert(rt_array_push(legacy_args, rt_string_new((const uint8_t*)"exit 0", 6)));
    int64_t legacy_pid = rt_process_spawn_piped("/bin/sh", legacy_args);
    assert(legacy_pid > 0);
    rt_array_free(legacy_args);
    assert(rt_process_wait_readable_v1(legacy_pid, 2, 0) == PIPED_WAIT_NOT_PIPED_V1);
    assert(rt_process_close_piped(legacy_pid));

    SplArray* args = rt_array_new(2);
    assert(rt_array_push(args, rt_string_new((const uint8_t*)"-c", 2)));
    const char* script = "cat; printf err-after-eof >&2";
    assert(rt_array_push(args, rt_string_new((const uint8_t*)script, strlen(script))));

    int64_t pid = rt_process_spawn_piped_split_v1("/bin/sh", 7, args);
    assert(pid > 0);
    rt_array_free(args);

    /* Before stdin EOF, cat has not exited so stderr has no bytes yet. */
    assert(rt_process_wait_readable_v1(pid, 2, 10) == PIPED_WAIT_TIMEOUT_V1);

    const uint8_t payload[7] = {0x00, 0xc3, 0xa9, 0x0a, 0x0d, 0x0a, 0xff};
    SplArray* data = rt_byte_array_new_len(7);
    memcpy(data->items, payload, 7);

    int64_t off = 0;
    for (int tries = 0; tries < 2000 && off < 7; tries++) {
        int64_t w = rt_process_write_stdin_bytes_some_v1(pid, data, off, 64);
        assert(w >= 0);
        off += w;
        if (off < 7) pause_ms();
    }
    assert(off == 7);
    rt_array_free(data);

    /* Close stdin so `cat` sees EOF and exits cleanly. */
    assert(rt_process_close_stdin_v1(pid) == 0);
    assert(rt_process_close_stdin_v1(pid) == 0);
    assert(rt_process_close_stdin_v1(-1) == -1);

    /* Both stdout and split stderr become readable within the deadline. */
    assert(rt_process_wait_readable_v1(pid, 1, 5000) == PIPED_WAIT_READY_V1);
    assert(rt_process_wait_readable_v1(pid, 2, 5000) == PIPED_WAIT_READY_V1);

    uint8_t got_out[64];
    size_t out_len = 0;
    uint8_t got_err[64];
    size_t err_len = 0;
    for (int tries = 0; tries < 5000; tries++) {
        SplArray* o = rt_process_read_stdout_bytes_v1(pid, 64);
        for (int64_t i = 0; i < rt_array_len(o) && out_len < sizeof(got_out); i++) {
            got_out[out_len++] = (uint8_t)rt_array_get(o, i);
        }
        rt_array_free(o);

        SplArray* e = rt_process_read_stderr_bytes_v1(pid, 64);
        for (int64_t i = 0; i < rt_array_len(e) && err_len < sizeof(got_err); i++) {
            got_err[err_len++] = (uint8_t)rt_array_get(e, i);
        }
        rt_array_free(e);

        if (rt_process_stdout_state(pid) == 1 && rt_process_stderr_state_v1(pid) == 1) {
            break;
        }
        pause_ms();
    }

    assert(out_len == 7);
    assert(memcmp(got_out, payload, 7) == 0);
    assert(err_len == strlen("err-after-eof"));
    assert(memcmp(got_err, "err-after-eof", err_len) == 0);
    assert(rt_process_wait_readable_v1(pid, 1, 0) == PIPED_WAIT_READY_V1);
    assert(rt_process_wait_readable_v1(pid, 2, 0) == PIPED_WAIT_READY_V1);

    SplArray* receipt = rt_process_piped_exit_status_value(pid);
    assert(rt_array_len(receipt) == 4);
    assert(rt_array_get(receipt, 0) == 1);
    assert(rt_array_get(receipt, 1) == 1);
    assert(rt_array_get(receipt, 2) == 0);
    rt_array_free(receipt);

    assert(rt_process_close_piped(pid));
    assert(rt_process_wait_readable_v1(pid, 2, 0) == PIPED_WAIT_UNKNOWN_V1);
    assert(rt_process_close_stdin_v1(pid) == -1);
    puts("process_piped_split_stdin_close_selfcheck: PASS");
    return 0;
}
#endif
