/*
 * Native C selfcheck for Gate 4 runtime reliability contracts:
 *   1. rt_channel_new_bounded / rt_channel_send_checked / rt_channel_send
 *      (REQ-PROD-005, NFR-PROD-003): authoritative Full (2) vs Closed (0)
 *      vs Accepted (1) status, zero-payload fidelity, FIFO drain after close,
 *      and legacy rt_channel_send compatibility.
 *   2. rt_serial_open fail-closed baud validation (REQ-PROD-009):
 *      unsupported baud speeds (0, -9600, 12345, 999999) and empty/invalid
 *      device paths return 0 instead of falling through to B115200/B38400.
 *
 * Run via:
 *   sh scripts/check/check-serial-baud-and-channel-checked.shs
 */

#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1
#endif
#if !defined(__APPLE__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "runtime.h"

#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

extern int64_t rt_channel_new_bounded(int64_t max_capacity);
extern int64_t rt_channel_send_checked(int64_t id, int64_t value);
extern int64_t rt_channel_send(int64_t id, int64_t value);
extern int64_t rt_channel_try_recv(int64_t id);
extern int64_t rt_channel_recv_checked(int64_t id, int64_t* out);
extern int64_t rt_channel_try_recv_checked(int64_t id, int64_t* out);
extern void rt_channel_close(int64_t id);
extern int64_t rt_channel_is_closed(int64_t id);

extern int64_t rt_serial_open(int64_t device_value, int64_t baud);
extern int64_t rt_serial_close(int64_t handle);

static int g_failures = 0;

#define CHECK(cond, msg)                                                       \
    do {                                                                       \
        if (!(cond)) {                                                         \
            fprintf(stderr, "FAIL: %s (line %d)\n", (msg), __LINE__);          \
            g_failures++;                                                      \
        }                                                                      \
    } while (0)

static int64_t make_text(const char* s) {
    return rt_string_new((const uint8_t*)s, (uint64_t)strlen(s));
}

static void test_channel_bounded_and_checked(void) {
    /* 1. Rejects non-positive capacity (0, -1) returning -1. */
    CHECK(rt_channel_new_bounded(0) == -1,
          "rt_channel_new_bounded(0) must return -1");
    CHECK(rt_channel_new_bounded(-1) == -1,
          "rt_channel_new_bounded(-1) must return -1");
    CHECK(rt_channel_new_bounded(-42) == -1,
          "rt_channel_new_bounded(-42) must return -1");

    /* 2. Capacity-2 channel accepts 2 items (1, 1), rejects 3rd while open with 2 (Full). */
    int64_t ch = rt_channel_new_bounded(2);
    CHECK(ch >= 0, "rt_channel_new_bounded(2) must succeed");
    CHECK(rt_channel_is_closed(ch) == 0, "new bounded channel must be open");

    CHECK(rt_channel_send_checked(ch, 101) == 1,
          "1st send on cap-2 channel must return 1 (Accepted)");
    CHECK(rt_channel_send_checked(ch, 202) == 1,
          "2nd send on cap-2 channel must return 1 (Accepted)");
    CHECK(rt_channel_send_checked(ch, 303) == 2,
          "3rd send on open full cap-2 channel must return 2 (Full, not 0)");
    CHECK(rt_channel_send_checked(ch, 404) == 2,
          "repeated send on open full cap-2 channel must stay 2 (Full)");

    /* 3. Drain 1 item via rt_channel_try_recv, retry 3rd item -> returns 1 (Accepted). */
    CHECK(rt_channel_try_recv(ch) == 101,
          "first try_recv must return 101 in FIFO order");
    CHECK(rt_channel_send_checked(ch, 303) == 1,
          "retried 3rd item after draining 1 must return 1 (Accepted)");
    CHECK(rt_channel_send_checked(ch, 404) == 2,
          "channel at capacity 2 again must return 2 (Full)");

    /* 4. After rt_channel_close, send_checked returns 0 (Closed) while buffered items drain FIFO. */
    rt_channel_close(ch);
    CHECK(rt_channel_is_closed(ch) == 1, "closed channel must report is_closed=1");
    CHECK(rt_channel_send_checked(ch, 505) == 0,
          "send_checked after close must return 0 (Closed)");
    CHECK(rt_channel_try_recv(ch) == 202,
          "post-close FIFO drain must yield 202 first");
    CHECK(rt_channel_try_recv(ch) == 303,
          "post-close FIFO drain must yield 303 second");
    CHECK(rt_channel_try_recv(ch) == 0,
          "empty drained closed channel try_recv returns 0");
    CHECK(rt_channel_send_checked(ch, 606) == 0,
          "send_checked on drained closed channel must return 0 (Closed)");

    /* 5. Round-trips real 0 payload cleanly before close. */
    int64_t ch_zero = rt_channel_new_bounded(3);
    CHECK(ch_zero >= 0, "rt_channel_new_bounded(3) for zero payload must succeed");
    CHECK(rt_channel_send_checked(ch_zero, 0) == 1,
          "sending real 0 payload must return 1 (Accepted)");
    CHECK(rt_channel_send_checked(ch_zero, 77) == 1,
          "sending 77 after 0 must return 1 (Accepted)");
    CHECK(rt_channel_send_checked(ch_zero, 0) == 1,
          "sending second real 0 payload must return 1 (Accepted)");
    CHECK(rt_channel_send_checked(ch_zero, 88) == 2,
          "4th send on cap-3 channel holding 0 payloads must return 2 (Full)");
    CHECK(rt_channel_try_recv(ch_zero) == 0,
          "first try_recv must round-trip real 0 payload");
    CHECK(rt_channel_try_recv(ch_zero) == 77,
          "second try_recv must return 77");
    CHECK(rt_channel_try_recv(ch_zero) == 0,
          "third try_recv must round-trip second real 0 payload");
    rt_channel_close(ch_zero);
    CHECK(rt_channel_send_checked(ch_zero, 0) == 0,
          "sending 0 after close must return 0 (Closed)");

    /* 6. Legacy rt_channel_send returns 1 on accept and 0 on full/closed/invalid. */
    int64_t ch_legacy = rt_channel_new_bounded(1);
    CHECK(ch_legacy >= 0, "rt_channel_new_bounded(1) for legacy check must succeed");
    CHECK(rt_channel_send(ch_legacy, 999) == 1,
          "legacy rt_channel_send on open non-full channel must return 1");
    CHECK(rt_channel_send(ch_legacy, 1000) == 0,
          "legacy rt_channel_send on full channel must return 0");
    CHECK(rt_channel_send_checked(ch_legacy, 1000) == 2,
          "rt_channel_send_checked on same full channel still returns 2 (Full)");
    CHECK(rt_channel_try_recv(ch_legacy) == 999,
          "legacy channel try_recv must yield 999");
    rt_channel_close(ch_legacy);
    CHECK(rt_channel_send(ch_legacy, 1001) == 0,
          "legacy rt_channel_send on closed channel must return 0");
    CHECK(rt_channel_send(-1, 1) == 0,
          "legacy rt_channel_send on invalid handle must return 0");
    CHECK(rt_channel_send_checked(-1, 1) == 0,
          "rt_channel_send_checked on invalid handle must return 0");
}

static void test_serial_open_fail_closed(void) {
    static const int64_t bad_bauds[] = {0, -9600, 12345, 999999};
    const size_t bad_count = sizeof(bad_bauds) / sizeof(bad_bauds[0]);

    /* 1. Rejects empty and invalid device paths returning 0. */
    CHECK(rt_serial_open(make_text(""), 115200) == 0,
          "rt_serial_open must reject empty device path");
    CHECK(rt_serial_open(0, 115200) == 0,
          "rt_serial_open must reject invalid non-text device handle (0)");
    CHECK(rt_serial_open(make_text("/dev/simple_nonexistent_serial_device_selfcheck"), 115200) == 0,
          "rt_serial_open must reject nonexistent device path");

    /* 2. Rejects unsupported baud speeds against /dev/null without fallthrough. */
    int64_t dev_null = make_text("/dev/null");
    for (size_t i = 0; i < bad_count; i++) {
        CHECK(rt_serial_open(dev_null, bad_bauds[i]) == 0,
              "rt_serial_open(/dev/null, unsupported_baud) must return 0");
    }

    /* 3. Live PTY check: proves a real openable TTY accepts standard bauds
     *    (115200, 9600) while failing closed (0) on unsupported bauds without
     *    falling through to B115200/B38400. */
    int pty_tested = 0;
    int master_fd = posix_openpt(O_RDWR | O_NOCTTY);
    if (master_fd >= 0) {
        if (grantpt(master_fd) == 0 && unlockpt(master_fd) == 0) {
            const char* slave_name = ptsname(master_fd);
            if (slave_name != NULL && slave_name[0] != '\0') {
                int64_t slave_text = make_text(slave_name);
                int64_t fd_115200 = rt_serial_open(slave_text, 115200);
                CHECK(fd_115200 > 0,
                      "rt_serial_open(pty, 115200) must open live PTY");
                if (fd_115200 > 0) {
                    (void)rt_serial_close(fd_115200);
                }

                int64_t fd_9600 = rt_serial_open(slave_text, 9600);
                CHECK(fd_9600 > 0,
                      "rt_serial_open(pty, 9600) must open live PTY");
                if (fd_9600 > 0) {
                    (void)rt_serial_close(fd_9600);
                }

                for (size_t i = 0; i < bad_count; i++) {
                    int64_t fd_bad = rt_serial_open(slave_text, bad_bauds[i]);
                    CHECK(fd_bad == 0,
                          "rt_serial_open(pty, unsupported_baud) must fail closed returning 0");
                    if (fd_bad > 0) {
                        (void)rt_serial_close(fd_bad);
                    }
                }
                pty_tested = 1;
            }
        }
        close(master_fd);
    }

    printf("serial_fail_closed_pty=%s\n", pty_tested ? "verified" : "unavailable");
}

typedef struct CheckedReceiveWaiter {
    pthread_mutex_t lock;
    pthread_cond_t changed;
    int entered;
    int done;
    int64_t channel;
    int64_t status;
    int64_t out;
} CheckedReceiveWaiter;

static void* checked_receive_waiter(void* arg) {
    CheckedReceiveWaiter* w = arg;
    pthread_mutex_lock(&w->lock);
    w->entered = 1;
    pthread_cond_broadcast(&w->changed);
    pthread_mutex_unlock(&w->lock);
    int64_t out = 12345;
    int64_t status = rt_channel_recv_checked(w->channel, &out);
    pthread_mutex_lock(&w->lock);
    w->status = status;
    w->out = out;
    w->done = 1;
    pthread_cond_broadcast(&w->changed);
    pthread_mutex_unlock(&w->lock);
    return NULL;
}

/* Returns 1 for observed flag, 0 for timeout, -1 for wait error. */
static int checked_wait_for(CheckedReceiveWaiter* w, int* flag, long ms) {
    struct timespec end;
    if (clock_gettime(CLOCK_REALTIME, &end) != 0) return -1;
    end.tv_sec += ms / 1000;
    end.tv_nsec += (ms % 1000) * 1000000L;
    if (end.tv_nsec >= 1000000000L) { end.tv_sec++; end.tv_nsec -= 1000000000L; }
    pthread_mutex_lock(&w->lock);
    int rc = 0;
    while (!*flag && rc == 0)
        rc = pthread_cond_timedwait(&w->changed, &w->lock, &end);
    int observed = *flag;
    pthread_mutex_unlock(&w->lock);
    if (observed) return 1;
    return rc == ETIMEDOUT ? 0 : -1;
}

static void test_channel_blocking_checked_receive(void) {
    /* Static lifetime is intentional: a broken provider may never return,
     * so on the bounded timeout the detached waiter cannot outlive storage. */
    static CheckedReceiveWaiter waiters[2];
    for (int close_instead = 0; close_instead < 2; ++close_instead) {
        CheckedReceiveWaiter* w = &waiters[close_instead];
        w->channel = rt_channel_new_bounded(1);
        CHECK(w->channel >= 0, "blocking receive channel allocation");
        if (w->channel < 0) continue;
        int err = pthread_mutex_init(&w->lock, NULL);
        CHECK(err == 0, "waiter mutex initialization");
        if (err) continue;
        err = pthread_cond_init(&w->changed, NULL);
        CHECK(err == 0, "waiter condition initialization");
        if (err) { pthread_mutex_destroy(&w->lock); continue; }
        pthread_t thread;
        err = pthread_create(&thread, NULL, checked_receive_waiter, w);
        CHECK(err == 0, "start checked receive waiter");
        if (err) { pthread_cond_destroy(&w->changed); pthread_mutex_destroy(&w->lock); continue; }
        CHECK(checked_wait_for(w, &w->entered, 5000) == 1, "waiter entered on open empty channel");
        CHECK(checked_wait_for(w, &w->done, 100) == 0, "blocking receive did not return early on open empty channel");
        if (close_instead) rt_channel_close(w->channel);
        else CHECK(rt_channel_send_checked(w->channel, 0) == 1, "send wakes blocking checked receive");
        if (checked_wait_for(w, &w->done, 5000) != 1) {
            CHECK(0, "blocking receive did not wake within bound");
            pthread_detach(thread);
            continue;
        }
        CHECK(pthread_join(thread, NULL) == 0, "join checked receive waiter");
        if (close_instead) CHECK(w->status == 0 && w->out == 12345, "close wakes waiter without writing output");
        else {
            CHECK(w->status == 1 && w->out == 0, "send wakes waiter with actual zero word");
            rt_channel_close(w->channel);
        }
        pthread_cond_destroy(&w->changed);
        pthread_mutex_destroy(&w->lock);
    }
}

static void test_channel_checked_receive(void) {
    int64_t ch = rt_channel_new_bounded(2);
    CHECK(ch >= 0, "checked receive channel allocation");
    if (ch < 0) return;
    int64_t out = 12345;
    CHECK(rt_channel_try_recv_checked(ch, &out) == 2 && out == 12345,
          "open empty is distinct and leaves output untouched");
    CHECK(rt_channel_send_checked(ch, 0) == 1, "queue actual zero word");
    CHECK(rt_channel_send_checked(ch, -17) == 1, "queue second word");
    CHECK(rt_channel_try_recv_checked(ch, NULL) == 0,
          "missing out pointer is rejected before dequeue");
    CHECK(rt_channel_try_recv_checked(ch, &out) == 1 && out == 0,
          "actual zero word is present, not empty");
    rt_channel_close(ch);
    CHECK(rt_channel_recv_checked(ch, &out) == 1 && out == -17,
          "closed channel drains buffered word via blocking receive");
    out = 12345;
    CHECK(rt_channel_recv_checked(ch, &out) == 0 && out == 12345,
          "closed empty returns closed and leaves output untouched");
    CHECK(rt_channel_try_recv_checked(ch, &out) == 0 && out == 12345,
          "closed empty nonblocking status is closed");
    CHECK(rt_channel_try_recv_checked(-1, &out) == 0 && out == 12345,
          "invalid handle leaves output untouched");
    printf("channel_checked_receive_status_out=verified\n");
}

int main(void) {
    test_channel_bounded_and_checked();
    test_channel_checked_receive();
    /* A regressed provider may hold its channel mutex and stall even the
     * controlling send/close. Bound the whole blocking test process, not
     * only the condition waits. Default SIGALRM termination fails the test. */
    signal(SIGALRM, SIG_DFL);
    alarm(30);
    test_channel_blocking_checked_receive();
    alarm(0);
    test_serial_open_fail_closed();

    if (g_failures != 0) {
        fprintf(stderr, "rt_serial_baud_and_channel_checked_selfcheck: FAIL (%d failures)\n",
                g_failures);
        return 1;
    }

    printf("rt_serial_baud_and_channel_checked_selfcheck: PASS\n");
    return 0;
}
