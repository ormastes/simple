#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_tcp_read_line_peek_selfcheck is POSIX-only; no Windows build"); return 77; }
#else
/* rt_io_tcp_read_line / rt_io_tcp_drain_line must not issue one read(2) per byte.
 *
 * The line readers looped `read(fd, &byte, 1)`: a 128-byte line cost 128
 * syscalls. tcp_echo_loopback (500 round trips of one 128-byte line) made
 * 128,003 read calls where the C peer makes 1,002, and took 45-58 ms against
 * 10 ms. The readers now peek what the socket holds and consume exactly
 * through the first newline (twin of read_line_chunked in the Rust runtime).
 *
 * Checks:
 *   1. cost (the red case): 500 lines of 128 bytes take at most 3 recv/read
 *      calls each, counted through the RT_IO_TCP_LINE_SYSCALL_COUNTER hook
 *      (2 per line measured; the bytewise loop took 128);
 *   2. nothing past the newline is consumed: two lines that arrived in one
 *      segment come back one at a time and rt_io_tcp_read still gets the
 *      remainder;
 *   3. a line that arrives in two segments is returned whole;
 *   4. end of stream without a newline returns the partial line, then nil;
 *   5. a line longer than the 4095-byte cap is returned in capped pieces;
 *   6. a pipe (not a socket, cannot be peeked) still reads line by line;
 *   7. rt_io_tcp_drain_line consumes exactly one line, caps at 8192 bytes and
 *      reports -1 at end of stream.
 *
 * Build + run (from the repo root):
 *   clang -std=gnu11 -O1 -o /tmp/rttrl src/runtime/test/rt_tcp_read_line_peek_selfcheck.c \
 *       -lm -lpthread -Wl,--unresolved-symbols=ignore-all && /tmp/rttrl
 */
#define RT_IO_TCP_LINE_SYSCALL_COUNTER 1
#include "../runtime_native.c"

static int failures = 0;
#define CHECK(cond, ...) do { if (!(cond)) { failures++; \
    fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__); fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); } } while (0)

static uint64_t syscalls(void) {
    return atomic_load_explicit(&rt_io_tcp_line_syscall_count, memory_order_relaxed);
}

static void send_all(int fd, const char* data, size_t len) {
    size_t sent = 0;
    while (sent < len) {
        ssize_t n = write(fd, data + sent, len - sent);
        if (n <= 0) { perror("write"); exit(2); }
        sent += (size_t)n;
    }
}

static void stream_pair(int pair[2]) {
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, pair) != 0) { perror("socketpair"); exit(2); }
}

/* 1 when `line` is a text equal to `want`. */
static int line_is(int64_t line, const char* want) {
    size_t n = strlen(want);
    if (line == rt_core_nil()) return 0;
    return rt_string_len(line) == (int64_t)n && memcmp(rt_string_data(line), want, n) == 0;
}

static void check_cost(void) {
    enum { LINES = 500, WIDTH = 128 };
    int pair[2]; stream_pair(pair);
    char line[WIDTH];
    memset(line, 'x', WIDTH - 1);
    line[WIDTH - 1] = '\n';
    uint64_t before = syscalls();
    for (int i = 0; i < LINES; i++) {
        send_all(pair[1], line, WIDTH);
        int64_t got = rt_io_tcp_read_line(pair[0]);
        CHECK(got != rt_core_nil() && rt_string_len(got) == WIDTH, "line %d has the wrong length", i);
    }
    uint64_t used = syscalls() - before;
    printf("cost: %d lines of %d bytes took %llu recv/read calls (%.2f per line; bytewise = %d)\n",
        LINES, WIDTH, (unsigned long long)used, (double)used / LINES, WIDTH);
    CHECK(used <= (uint64_t)LINES * 3, "%llu calls for %d lines; limit %d",
        (unsigned long long)used, LINES, LINES * 3);
    close(pair[0]); close(pair[1]);
}

static void check_no_over_consume(void) {
    int pair[2]; stream_pair(pair);
    send_all(pair[1], "a\nbb\nREST", 9);
    CHECK(line_is(rt_io_tcp_read_line(pair[0]), "a\n"), "first line of a shared segment");
    CHECK(line_is(rt_io_tcp_read_line(pair[0]), "bb\n"), "second line of a shared segment");
    int64_t rest = rt_io_tcp_read(pair[0], 16);
    SplArray* bytes = (SplArray*)(uintptr_t)rest;
    CHECK(rest != rt_core_nil() && rt_array_len(bytes) == 4 &&
        memcmp((void*)(uintptr_t)rt_array_data_ptr(bytes), "REST", 4) == 0,
        "the bytes after the newline must stay in the socket for rt_io_tcp_read");
    close(pair[0]); close(pair[1]);
}

static void* late_writer(void* arg) {
    int fd = *(int*)arg;
    usleep(50 * 1000);
    send_all(fd, "tial\nnext\n", 10);
    return NULL;
}

static void check_split_line(void) {
    int pair[2]; stream_pair(pair);
    send_all(pair[1], "par", 3);
    pthread_t writer;
    if (pthread_create(&writer, NULL, late_writer, &pair[1]) != 0) { perror("pthread_create"); exit(2); }
    CHECK(line_is(rt_io_tcp_read_line(pair[0]), "partial\n"), "a line split across two segments");
    CHECK(line_is(rt_io_tcp_read_line(pair[0]), "next\n"), "the line after a split line");
    pthread_join(writer, NULL);
    close(pair[0]); close(pair[1]);
}

static void check_eof(void) {
    int pair[2]; stream_pair(pair);
    send_all(pair[1], "tail", 4);
    close(pair[1]);
    CHECK(line_is(rt_io_tcp_read_line(pair[0]), "tail"), "partial line at end of stream");
    CHECK(rt_io_tcp_read_line(pair[0]) == rt_core_nil(), "nil after end of stream");
    close(pair[0]);
}

static void check_long_line(void) {
    enum { LONG = 5000 };
    int pair[2]; stream_pair(pair);
    char* data = (char*)malloc(LONG + 1);
    memset(data, 'y', LONG);
    data[LONG] = '\n';
    send_all(pair[1], data, LONG + 1);
    free(data);
    int64_t first = rt_io_tcp_read_line(pair[0]);
    CHECK(first != rt_core_nil() && rt_string_len(first) == 4095, "an over-long line is capped at 4095 bytes");
    int64_t second = rt_io_tcp_read_line(pair[0]);
    CHECK(second != rt_core_nil() && rt_string_len(second) == LONG + 1 - 4095,
        "the rest of an over-long line ends at its newline");
    CHECK(second != rt_core_nil() && rt_string_data(second)[rt_string_len(second) - 1] == '\n',
        "the rest of an over-long line keeps its newline");
    close(pair[0]); close(pair[1]);
}

static void check_pipe(void) {
    int fds[2];
    if (pipe(fds) != 0) { perror("pipe"); exit(2); }
    send_all(fds[1], "p1\np22\nend", 10);
    close(fds[1]);
    CHECK(line_is(rt_io_tcp_read_line(fds[0]), "p1\n"), "first line from a pipe");
    CHECK(line_is(rt_io_tcp_read_line(fds[0]), "p22\n"), "second line from a pipe");
    CHECK(rt_io_tcp_drain_line(fds[0]) == 3, "drain of an unterminated pipe tail");
    CHECK(rt_io_tcp_read_line(fds[0]) == rt_core_nil(), "nil at the end of a pipe");
    close(fds[0]);
}

static void* wide_writer(void* arg) {
    int fd = *(int*)arg;
    enum { WIDE = 9000 };
    char* data = (char*)malloc(WIDE);
    if (!data) { perror("malloc"); exit(2); }
    memset(data, 'z', WIDE);
    send_all(fd, data, WIDE);
    free(data);
    close(fd);
    return NULL;
}

static void check_drain(void) {
    int pair[2]; stream_pair(pair);
    send_all(pair[1], "abc\ndef\n", 8);
    CHECK(rt_io_tcp_drain_line(pair[0]) == 4, "drain consumes one line");
    CHECK(line_is(rt_io_tcp_read_line(pair[0]), "def\n"), "the line after a drained line");
    enum { WIDE = 9000 };
    pthread_t writer;
    if (pthread_create(&writer, NULL, wide_writer, &pair[1]) != 0) { perror("pthread_create"); exit(2); }
    CHECK(rt_io_tcp_drain_line(pair[0]) == 8192, "drain caps at 8192 bytes");
    CHECK(rt_io_tcp_drain_line(pair[0]) == WIDE - 8192, "drain of the remainder");
    CHECK(rt_io_tcp_drain_line(pair[0]) == -1, "drain reports -1 at end of stream");
    pthread_join(writer, NULL);
    close(pair[0]);
}

int main(void) {
    check_cost();
    check_no_over_consume();
    check_split_line();
    check_eof();
    check_long_line();
    check_pipe();
    check_drain();
    if (failures) {
        fprintf(stderr, "rt_tcp_read_line_peek_selfcheck: %d check(s) FAILED\n", failures);
        return 1;
    }
    puts("rt_tcp_read_line_peek_selfcheck: PASS");
    return 0;
}
#endif
