/* Deterministic Linux signal test for the sibling deadline paths of the
 * production bounded stdin read (rt_stdin_read_timeout_v1):
 *   data_after_eintr  - data written after repeated EINTR is returned promptly
 *   zero_timeout      - 0 and negative timeouts return empty without waiting
 *   storm_short       - a signal storm that outlasts a short timeout must not
 *                       stretch the deadline until late data arrives
 * Driven by test/01_unit/runtime/rt_stdin_read_timeout_siblings_spec.spl. */
#define _POSIX_C_SOURCE 200809L
#include "runtime.h"

#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

int64_t rt_stdin_read_timeout_v1(int64_t size, int64_t timeout_ms);

static SplArray g_empty_array;
static SplArray g_data_array;
static unsigned char g_bytes[64];
static int g_byte_count;
static volatile sig_atomic_t g_signals_seen;
static int g_failures;
static pthread_t g_reader_thread;
static int g_write_fd = -1;

#define CHECK(condition, message) do { \
    if (condition) printf("PASS %s\n", message); \
    else { printf("FAIL %s\n", message); ++g_failures; } \
} while (0)

/* Recording array-ABI shims: cap 0 is the empty result, cap > 0 records the
 * pushed bytes (pushed as tagged ints, value << 3). */
SplArray* rt_array_new(int64_t cap) {
    if (cap > 0) {
        g_byte_count = 0;
        return &g_data_array;
    }
    return &g_empty_array;
}

int8_t rt_array_push(SplArray* array, int64_t value) {
    if (array == &g_data_array && g_byte_count < (int)sizeof(g_bytes))
        g_bytes[g_byte_count++] = (unsigned char)(value >> 3);
    return 1;
}

static void handle_signal(int signal_number) {
    (void)signal_number;
    ++g_signals_seen;
}

static void sleep_ms(long milliseconds) {
    struct timespec remaining = { milliseconds / 1000,
        (milliseconds % 1000) * 1000000L };
    while (nanosleep(&remaining, &remaining) != 0 && errno == EINTR) {}
}

static int64_t monotonic_ns(void) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) return -1;
    return (int64_t)now.tv_sec * INT64_C(1000000000) + now.tv_nsec;
}

/* Interrupter plan: `signals` SIGUSR1 every 20 ms after a 40 ms lead-in,
 * then write "ok\n" `write_after_ms` after the last signal (< 0: no write). */
struct plan { int signals; long write_after_ms; };

static void* interrupter(void* arg) {
    const struct plan* p = (const struct plan*)arg;
    sleep_ms(40);
    for (int i = 0; i < p->signals; ++i) {
        sleep_ms(20);
        (void)pthread_kill(g_reader_thread, SIGUSR1);
    }
    if (p->write_after_ms >= 0) {
        sleep_ms(p->write_after_ms);
        if (write(g_write_fd, "ok\n", 3) != 3) perror("write");
    }
    return NULL;
}

static int64_t timed_read(const struct plan* p, int64_t timeout_ms,
        int64_t* elapsed_ms) {
    g_signals_seen = 0;
    g_byte_count = 0;
    pthread_t thread;
    if (pthread_create(&thread, NULL, interrupter, (void*)p) != 0) {
        perror("pthread_create");
        return -1;
    }
    int64_t start = monotonic_ns();
    int64_t result = rt_stdin_read_timeout_v1(16, timeout_ms);
    int64_t end = monotonic_ns();
    (void)pthread_join(thread, NULL);
    *elapsed_ms = (end - start + 999999) / 1000000;
    return result;
}

static int case_data_after_eintr(void) {
    struct plan p = { 4, 60 };
    int64_t elapsed = 0;
    int64_t result = timed_read(&p, 1000, &elapsed);
    printf("case=data_after_eintr elapsed_ms=%lld signals=%d bytes=%d\n",
        (long long)elapsed, (int)g_signals_seen, g_byte_count);
    CHECK(g_signals_seen >= 3, "data_after_eintr: signals interrupted the poll first");
    CHECK(result == (int64_t)(uintptr_t)&g_data_array,
        "data_after_eintr: late data is returned as a nonempty byte array");
    CHECK(g_byte_count == 3 && memcmp(g_bytes, "ok\n", 3) == 0,
        "data_after_eintr: returned bytes are exactly \"ok\\n\"");
    CHECK(elapsed >= 120 && elapsed < 600,
        "data_after_eintr: returns when data arrives, well before the 1000 ms deadline");
    return 0;
}

static int case_zero_timeout(void) {
    struct plan none = { 0, -1 };
    int64_t elapsed = 0;
    int64_t result = timed_read(&none, 0, &elapsed);
    printf("case=zero_timeout elapsed_ms=%lld\n", (long long)elapsed);
    CHECK(result == (int64_t)(uintptr_t)&g_empty_array,
        "zero_timeout: empty pipe with timeout 0 returns the empty byte array");
    CHECK(elapsed < 40, "zero_timeout: timeout 0 does not wait");
    result = timed_read(&none, -250, &elapsed);
    printf("case=negative_timeout elapsed_ms=%lld\n", (long long)elapsed);
    CHECK(result == (int64_t)(uintptr_t)&g_empty_array,
        "negative_timeout: a negative timeout is clamped to 0 and returns empty");
    CHECK(elapsed < 40, "negative_timeout: a negative timeout does not wait");
    return 0;
}

static int case_storm_short(void) {
    /* 15 signals every 20 ms (last at ~340 ms) against a 100 ms timeout,
     * data written ~30 ms after the last signal. A restarting timeout keeps
     * polling past 100 ms and returns the late data instead of timing out. */
    struct plan p = { 15, 30 };
    int64_t elapsed = 0;
    int64_t result = timed_read(&p, 100, &elapsed);
    printf("case=storm_short elapsed_ms=%lld signals=%d bytes=%d timeout_ms=100\n",
        (long long)elapsed, (int)g_signals_seen, g_byte_count);
    CHECK(result == (int64_t)(uintptr_t)&g_empty_array && g_byte_count == 0,
        "storm_short: data written after the deadline is not returned");
    CHECK(elapsed >= 80 && elapsed < 250,
        "storm_short: a signal storm does not stretch a 100 ms timeout");
    return 0;
}

int main(void) {
    int saved_stdin = dup(STDIN_FILENO);
    int pipe_fds[2];
    if (saved_stdin < 0 || pipe(pipe_fds) != 0 ||
            dup2(pipe_fds[0], STDIN_FILENO) < 0) {
        perror("prepare stdin pipe");
        return 2;
    }
    close(pipe_fds[0]);
    g_write_fd = pipe_fds[1];

    struct sigaction action;
    memset(&action, 0, sizeof(action));
    action.sa_handler = handle_signal;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGUSR1, &action, NULL) != 0) {
        perror("sigaction");
        return 2;
    }
    g_reader_thread = pthread_self();

    case_data_after_eintr();
    case_zero_timeout();
    case_storm_short();

    close(pipe_fds[1]);
    if (dup2(saved_stdin, STDIN_FILENO) < 0) return 2;
    close(saved_stdin);
    if (g_failures != 0) return 1;
    puts("PASS — production stdin timeout sibling deadline selfcheck");
    return 0;
}
