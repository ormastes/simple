/* Unit tests for Darwin V2 + bounded/observed owned process lifecycle (TODO 331).
 * Standalone C test: defines RT_PROCESS_OWNED_TESTING + RT_PROCESS_OWNED_CORE_ONLY
 * and includes runtime_process_owned.c directly, matching runtime_process_owned_selfcheck.c. */
#if !defined(__APPLE__)
#include <stdio.h>
int main(void) {
    puts("SKIP: runtime_process_owned_darwin_v2_test is Darwin-only");
    return 0;
}
#else

#define RT_PROCESS_OWNED_TESTING 1
#define RT_PROCESS_OWNED_CORE_ONLY 1
#define RT_OWNED_EXTERNAL_PIN 1
#include "runtime.h"
#include <stdlib.h>
#include <errno.h>

SplArray* rt_array_new(int64_t capacity) {
    SplArray* a = calloc(1, sizeof(*a));
    if (!a) return NULL;
    a->cap = capacity > 0 ? capacity : 1;
    a->items = calloc((size_t)a->cap, sizeof(*a->items));
    return a;
}
int64_t rt_array_len(SplArray* a) { return a ? a->len : -1; }
int64_t rt_array_get(SplArray* a, int64_t i) {
    return a && i >= 0 && i < a->len ? a->items[i].as_int : 0;
}
int8_t rt_array_push(SplArray* a, int64_t value) {
    if (!a || a->len >= a->cap) return 0;
    a->items[a->len++].as_int = value; return 1;
}
int8_t rt_array_set(SplArray* a, int64_t i, int64_t value) {
    if (!a || i < 0 || i >= a->len) return 0;
    a->items[i].as_int = value; return 1;
}
int64_t rt_value_int(int64_t value) { return value; }
int64_t rt_value_as_int(int64_t value) { return value; }
int8_t rt_value_is_int(int64_t value) { (void)value; return 1; }
void rt_array_free(SplArray* a) { if (a) { free(a->items); free(a); } }
int64_t rt_array_bytes_validate(int64_t value) {
    SplArray* a = (SplArray*)(uintptr_t)value;
    if (!a) return -1;
    for (int64_t i = 0; i < a->len; i++)
        if (rt_array_get(a, i) < 0 || rt_array_get(a, i) > 255) return -1;
    return a->len;
}
int64_t rt_array_bytes_copy_checked(int64_t value, uint8_t* out, int64_t cap) {
    int64_t n = rt_array_bytes_validate(value);
    if (n < 0 || n > cap) return -1;
    SplArray* a = (SplArray*)(uintptr_t)value;
    for (int64_t i = 0; i < n; i++) out[i] = (uint8_t)rt_array_get(a, i);
    return n;
}
int64_t rt_process_acquire_pinned_executable(int64_t handle) {
    (void)handle; errno = ENOTSUP; return -1;
}
int rt_process_close_pinned_executable_owned_value(int64_t handle) { (void)handle; return 0; }
SplArray* rt_process_pinned_executable_sha256_value(int64_t handle) {
    (void)handle; return rt_array_new(0);
}

#include "runtime_process_owned.c"

#include <assert.h>
#include <stdio.h>
#include <string.h>

static void check_direct_and_tree_sampling(void) {
    char out[4096], err[4096];
    RtOwnedProcessReceipt receipt;
    RtOwnedProcessObservationV1 obs;
    const char* argv[] = {
        "/bin/sh", "-c",
        "/bin/sleep 0.25 & /bin/sleep 0.25 & wait; printf 'tree-done\\n'",
        NULL
    };
    memset(&receipt, 0, sizeof(receipt));
    memset(&obs, 0, sizeof(obs));
    assert(rt_process_run_owned_observed_bounded("/bin/sh", argv, 5000, 4096,
                                                 out, sizeof(out), err, sizeof(err),
                                                 &receipt, &obs));
    assert(receipt.version == RT_OWNED_PROCESS_RECEIPT_VERSION);
    assert(receipt.pid > 0 && receipt.process_group_id == receipt.pid);
    assert(receipt.start_identity != 0);
    assert(receipt.reaped == 1 && receipt.exit_code == 0 && receipt.runtime_error == 0);
    assert(strcmp(out, "tree-done\n") == 0);
    assert(obs.version == RT_OWNED_PROCESS_OBSERVATION_VERSION);
    assert((obs.evidence_flags & RT_PROCESS_EVIDENCE_DIRECT_CHILD_RUSAGE) != 0);
    assert((obs.evidence_flags & RT_PROCESS_EVIDENCE_SAMPLED_TREE) != 0);
    assert(obs.peak_direct_child_rss_bytes > 0);
    assert(obs.peak_tree_charge_bytes > 0);
    assert(obs.pids_peak >= 2);
    assert(obs.termination_signal == 0 && obs.runtime_error == 0);
}

static void check_wall_timeout_and_signal(void) {
    char out[512], err[512];
    RtOwnedProcessReceipt receipt;
    RtOwnedProcessObservationV1 obs;
    const char* sleep_argv[] = {"/bin/sh", "-c", "sleep 2", NULL};
    assert(rt_process_run_owned_observed_bounded("/bin/sh", sleep_argv, 60, 512,
                                                 out, sizeof(out), err, sizeof(err),
                                                 &receipt, &obs));
    assert(receipt.timed_out == 1);
    assert(receipt.term_sent == 1);
    assert(receipt.identity_revalidated == 1);
    assert(receipt.reaped == 1);
    assert(receipt.runtime_error == 0);
    assert(obs.termination_signal == SIGTERM || obs.termination_signal == SIGKILL);

    const char* segv_argv[] = {"/bin/sh", "-c", "kill -SEGV $$", NULL};
    assert(rt_process_run_owned_observed_bounded("/bin/sh", segv_argv, 2000, 512,
                                                 out, sizeof(out), err, sizeof(err),
                                                 &receipt, &obs));
    assert(receipt.timed_out == 0 && receipt.reaped == 1);
    assert(receipt.exit_code == 139);
    assert(obs.termination_signal == SIGSEGV);
}

static void check_async_v2_and_guards(void) {
    RtOwnedProcessCancelReceipt cancel;
    assert(!rt_process_owned_cancel(0, 1, 0, 1, &cancel));
    assert(cancel.runtime_error == ESTALE);
    assert(!rt_process_owned_cancel(0, 1, -1, 1, &cancel));
    assert(cancel.runtime_error == ESTALE);
    assert(!rt_process_owned_terminate(-1, 1));
    assert(!rt_process_owned_terminate(1, 1));

    const char* argv[] = {"/bin/sh", "-c", "sleep 2", NULL};
    RtOwnedProcessTokenV2 token = {0, 0};
    RtOwnedProcessStartReceiptV2 start;
    assert(rt_process_owned_start_v2("/bin/sh", argv, 5000, 100, 4096, &token, &start));
    assert(start.accepted == 1 && start.runtime_error == 0);
    assert(token.high != 0 || token.low != 0);

    RtOwnedProcessCancelReceipt creq;
    assert(rt_process_owned_cancel_v2(token, &creq));
    assert(creq.accepted == 1 && creq.term_sent == 1 && creq.runtime_error == 0);

    char out[256], err[256];
    RtOwnedProcessPollReceiptV2 poll;
    assert(rt_process_owned_poll_v2(token, 10, out, sizeof(out), err, sizeof(err), &poll));
    assert(poll.terminal == 1 && poll.reaped == 1 && poll.cancel_requested == 1);

    RtOwnedProcessResultV2 res;
    assert(rt_process_owned_result_v2(token, &res));
    assert(res.reaped == 1 && res.cancel_requested == 1 && res.term_sent == 1);

    RtOwnedProcessObservationV1 obs;
    assert(rt_process_owned_observation_v1(token, &obs));
    assert((obs.evidence_flags & RT_PROCESS_EVIDENCE_DIRECT_CHILD_RUSAGE) != 0);
    assert(obs.termination_signal == SIGTERM || obs.termination_signal == SIGKILL);

    RtOwnedProcessResultV2 collected;
    assert(rt_process_owned_collect_v2(token, &collected));
    assert(collected.reaped == 1 && collected.runtime_error == 0);

    /* Token is invalid after collect. */
    assert(!rt_process_owned_collect_v2(token, &collected));
    assert(collected.runtime_error == ESTALE);
}

int main(void) {
    check_direct_and_tree_sampling();
    check_wall_timeout_and_signal();
    check_async_v2_and_guards();
    puts("runtime_process_owned_darwin_v2_test: PASS");
    return 0;
}
#endif
