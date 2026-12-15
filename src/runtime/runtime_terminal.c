/*
 * Terminal primitives for the core-C bootstrap runtime.
 *
 * The public ABI is declared by std.nogc_sync_mut.tui.terminal.  Tuple
 * results are runtime tuple handles, not C aggregate returns: this is the
 * normal native ABI for an extern `-> (i64, i64)`.
 */
#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif
#include "runtime.h"

#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <string.h>
#include <limits.h>

#if defined(_WIN32)
#include <windows.h>
#include <io.h>
#else
#include <errno.h>
#include <poll.h>
#include <sys/ioctl.h>
#include <sys/uio.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
#endif

#define RT_TERM_OUT_BUF_SIZE 65536
#define RT_TERM_IN_BUF_SIZE  4096

static unsigned char rt_term_out_buf[RT_TERM_OUT_BUF_SIZE];
static size_t rt_term_out_len = 0;

static unsigned char rt_stdin_buf[RT_TERM_IN_BUF_SIZE];
static size_t rt_stdin_head = 0;
static size_t rt_stdin_tail = 0;

/* `cs` polls the size every 50 ms, and compiled code never frees this
 * Foreign-origin tuple, so a fresh tuple per call grew RSS without bound
 * (caret_cs_jit_lane_never_frees_rss_growth_2026-11-14). The tuple is never
 * mutated after birth, so the thread's last permanent tuple is handed out
 * again while the size is unchanged; a resize births a new one and leaves the
 * old one to whoever still holds it. A tuple born under a scope or session
 * owner is reclaimed with that owner, so it is returned but never cached
 * (rt_allocation_owner_identity_v1 is 0 only for a permanent birth).
 * Before reuse the cached handle must still be a registered 2-tuple
 * (rt_tuple_len answers -1 for a freed handle), not an rc root (an rc share
 * would let a later release free it under the next caller), and must still
 * hold this size; otherwise a fresh tuple is born. */
static _Thread_local int64_t rt_terminal_size_cached = 0;
static _Thread_local int64_t rt_terminal_size_cached_cols = 0;
static _Thread_local int64_t rt_terminal_size_cached_rows = 0;

static int rt_terminal_size_cached_live(int64_t cols, int64_t rows) {
    int64_t cached = rt_terminal_size_cached;
    return cached && rt_terminal_size_cached_cols == cols &&
        rt_terminal_size_cached_rows == rows &&
        rt_tuple_len(cached) == 2 && rt_rc_count(cached) < 0 &&
        rt_tuple_get(cached, 0) == rt_value_int(cols) &&
        rt_tuple_get(cached, 1) == rt_value_int(rows);
}

static int64_t rt_terminal_size_tuple(int64_t cols, int64_t rows) {
    if (rt_terminal_size_cached_live(cols, rows)) {
        return rt_terminal_size_cached;
    }
    rt_terminal_size_cached = 0;
    int permanent = rt_allocation_owner_identity_v1() == 0;
    int64_t tuple = rt_tuple_new(2);
    if (!tuple) return 0;
    if (!rt_tuple_set(tuple, 0, rt_value_int(cols))) return 0;
    if (!rt_tuple_set(tuple, 1, rt_value_int(rows))) return 0;
    if (permanent) {
        rt_terminal_size_cached = tuple;
        rt_terminal_size_cached_cols = cols;
        rt_terminal_size_cached_rows = rows;
    }
    return tuple;
}

#if defined(_WIN32)
static HANDLE rt_terminal_input = INVALID_HANDLE_VALUE;
static DWORD rt_terminal_saved_mode = 0;
static int rt_terminal_raw_active = 0;

static bool rt_terminal_write_all_raw(const unsigned char* ptr, size_t len) {
    HANDLE output = GetStdHandle(STD_OUTPUT_HANDLE);
    if (output == INVALID_HANDLE_VALUE || output == NULL) return false;
    size_t off = 0;
    while (off < len) {
        DWORD chunk = (len - off > 0x7FFFFFFFu) ? 0x7FFFFFFFu : (DWORD)(len - off);
        DWORD written = 0;
        if (!WriteFile(output, ptr + off, chunk, &written, NULL) || written == 0)
            return false;
        off += (size_t)written;
    }
    return true;
}

bool spl_terminal_flush_stdout(void) {
    if (rt_term_out_len == 0) return true;
    bool ok = rt_terminal_write_all_raw(rt_term_out_buf, rt_term_out_len);
    rt_term_out_len = 0;
    return ok;
}

bool rt_terminal_is_tty(void) {
    DWORD mode = 0;
    HANDLE input = GetStdHandle(STD_INPUT_HANDLE);
    return input != INVALID_HANDLE_VALUE && input != NULL && GetConsoleMode(input, &mode) != 0;
}

bool rt_terminal_stdout_is_tty(void) {
    DWORD mode = 0;
    HANDLE output = GetStdHandle(STD_OUTPUT_HANDLE);
    return output != INVALID_HANDLE_VALUE && output != NULL && GetConsoleMode(output, &mode) != 0;
}

bool rt_terminal_enable_raw_mode(void) {
    DWORD mode = 0;
    HANDLE input = GetStdHandle(STD_INPUT_HANDLE);
    if (rt_terminal_raw_active) return true;
    if (input == INVALID_HANDLE_VALUE || input == NULL || !GetConsoleMode(input, &mode)) return false;
    DWORD raw = mode & ~(ENABLE_ECHO_INPUT | ENABLE_LINE_INPUT | ENABLE_PROCESSED_INPUT);
    if (!SetConsoleMode(input, raw)) return false;
    rt_terminal_input = input;
    rt_terminal_saved_mode = mode;
    rt_terminal_raw_active = 1;
    return true;
}

bool rt_terminal_disable_raw_mode(void) {
    (void)spl_terminal_flush_stdout();
    if (!rt_terminal_raw_active) return true;
    if (rt_terminal_input == INVALID_HANDLE_VALUE || !SetConsoleMode(rt_terminal_input, rt_terminal_saved_mode)) return false;
    rt_terminal_raw_active = 0;
    rt_terminal_input = INVALID_HANDLE_VALUE;
    return true;
}

int64_t rt_terminal_get_size(void) {
    CONSOLE_SCREEN_BUFFER_INFO info;
    HANDLE output = GetStdHandle(STD_OUTPUT_HANDLE);
    if (output != INVALID_HANDLE_VALUE && output != NULL && GetConsoleScreenBufferInfo(output, &info)) {
        int64_t cols = (int64_t)(info.srWindow.Right - info.srWindow.Left + 1);
        int64_t rows = (int64_t)(info.srWindow.Bottom - info.srWindow.Top + 1);
        if (cols > 0 && rows > 0) return rt_terminal_size_tuple(cols, rows);
    }
    return rt_terminal_size_tuple(80, 24);
}

int64_t rt_stdin_read_byte(void) {
    if (rt_stdin_head < rt_stdin_tail) {
        return (int64_t)rt_stdin_buf[rt_stdin_head++];
    }
    HANDLE input = GetStdHandle(STD_INPUT_HANDLE);
    if (input == INVALID_HANDLE_VALUE || input == NULL) return -1;
    DWORD read_count = 0;
    if (!ReadFile(input, rt_stdin_buf, sizeof(rt_stdin_buf), &read_count, NULL) || read_count == 0) {
        return -1;
    }
    rt_stdin_head = 1;
    rt_stdin_tail = (size_t)read_count;
    return (int64_t)rt_stdin_buf[0];
}
#else
static struct termios rt_terminal_saved_mode;
static int rt_terminal_raw_active = 0;

static bool rt_terminal_write_all_raw(const unsigned char* ptr, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = write(STDOUT_FILENO, ptr + off, len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (n == 0) return false;
        off += (size_t)n;
    }
    return true;
}

static bool rt_terminal_writev_two(const unsigned char* a, size_t alen,
                                   const unsigned char* b, size_t blen) {
    size_t off0 = 0;
    size_t off1 = 0;
    while (off0 < alen || off1 < blen) {
        int cnt = 0;
        struct iovec cur[2];
        if (off0 < alen) {
            cur[cnt].iov_base = (void*)(a + off0);
            cur[cnt].iov_len  = alen - off0;
            cnt++;
        }
        if (off1 < blen) {
            cur[cnt].iov_base = (void*)(b + off1);
            cur[cnt].iov_len  = blen - off1;
            cnt++;
        }
        ssize_t n = writev(STDOUT_FILENO, cur, cnt);
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (n == 0) return false;
        size_t rem = (size_t)n;
        if (off0 < alen) {
            size_t take0 = alen - off0;
            if (rem <= take0) {
                off0 += rem;
                rem = 0;
            } else {
                off0 = alen;
                rem -= take0;
            }
        }
        if (rem > 0 && off1 < blen) {
            off1 += rem;
        }
    }
    return true;
}

bool spl_terminal_flush_stdout(void) {
    if (rt_term_out_len == 0) return true;
    size_t len = rt_term_out_len;
    rt_term_out_len = 0;
    return rt_terminal_write_all_raw(rt_term_out_buf, len);
}

bool rt_terminal_is_tty(void) {
    return isatty(STDIN_FILENO) == 1;
}

bool rt_terminal_stdout_is_tty(void) {
    return isatty(STDOUT_FILENO) == 1;
}

bool rt_terminal_enable_raw_mode(void) {
    struct termios raw;
    if (rt_terminal_raw_active) return true;
    if (!rt_terminal_is_tty() || tcgetattr(STDIN_FILENO, &rt_terminal_saved_mode) != 0) return false;
    raw = rt_terminal_saved_mode;
    raw.c_iflag &= (tcflag_t)~(IGNBRK | BRKINT | PARMRK | ISTRIP | INLCR | IGNCR | ICRNL | IXON);
    raw.c_oflag &= (tcflag_t)~OPOST;
    raw.c_lflag &= (tcflag_t)~(ECHO | ECHONL | ICANON | ISIG | IEXTEN);
    raw.c_cflag &= (tcflag_t)~(CSIZE | PARENB);
    raw.c_cflag |= CS8;
    raw.c_cc[VMIN] = 1;
    raw.c_cc[VTIME] = 0;
    if (tcsetattr(STDIN_FILENO, TCSAFLUSH, &raw) != 0) return false;
    rt_terminal_raw_active = 1;
    return true;
}

bool rt_terminal_disable_raw_mode(void) {
    (void)spl_terminal_flush_stdout();
    if (!rt_terminal_raw_active) return true;
    if (tcsetattr(STDIN_FILENO, TCSAFLUSH, &rt_terminal_saved_mode) != 0) return false;
    rt_terminal_raw_active = 0;
    return true;
}

int64_t rt_terminal_get_size(void) {
    struct winsize size;
    if (ioctl(STDOUT_FILENO, TIOCGWINSZ, &size) == 0 && size.ws_col > 0 && size.ws_row > 0) {
        return rt_terminal_size_tuple((int64_t)size.ws_col, (int64_t)size.ws_row);
    }
    return rt_terminal_size_tuple(80, 24);
}

int64_t rt_stdin_read_byte(void) {
    if (rt_stdin_head < rt_stdin_tail) {
        return (int64_t)rt_stdin_buf[rt_stdin_head++];
    }
    ssize_t read_count;
    do {
        read_count = read(STDIN_FILENO, rt_stdin_buf, sizeof(rt_stdin_buf));
    } while (read_count < 0 && errno == EINTR);
    if (read_count <= 0) {
        rt_stdin_head = 0;
        rt_stdin_tail = 0;
        return -1;
    }
    rt_stdin_head = 1;
    rt_stdin_tail = (size_t)read_count;
    return (int64_t)rt_stdin_buf[0];
}
#endif

int64_t spl_terminal_write_buf(const uint8_t* bytes, int64_t len) {
    if (!bytes || len <= 0) return 0;
    size_t ulen = (size_t)len;
    if (rt_term_out_len + ulen <= sizeof(rt_term_out_buf)) {
        memcpy(rt_term_out_buf + rt_term_out_len, bytes, ulen);
        rt_term_out_len += ulen;
        return len;
    }
#if !defined(_WIN32)
    if (rt_term_out_len > 0 && ulen > sizeof(rt_term_out_buf)) {
        size_t buffered = rt_term_out_len;
        rt_term_out_len = 0;
        return rt_terminal_writev_two(rt_term_out_buf, buffered, bytes, ulen) ? len : -1;
    }
#endif
    if (!spl_terminal_flush_stdout()) return -1;
    if (ulen <= sizeof(rt_term_out_buf)) {
        memcpy(rt_term_out_buf, bytes, ulen);
        rt_term_out_len = ulen;
        return len;
    }
    return rt_terminal_write_all_raw(bytes, ulen) ? len : -1;
}

int64_t spl_terminal_write_batch(int64_t text_val) {
    const uint8_t* bytes = rt_string_data(text_val);
    int64_t len = rt_string_len(text_val);
    if (!bytes || len <= 0) return 0;
    return spl_terminal_write_buf(bytes, len);
}

int64_t spl_terminal_buffered_len(void) {
    return (int64_t)rt_term_out_len;
}

int64_t spl_stdin_buffered_available(void) {
    return (int64_t)(rt_stdin_tail - rt_stdin_head);
}

void spl_stdin_reset_buffer(void) {
    rt_stdin_head = 0;
    rt_stdin_tail = 0;
}

bool rt_term_poll(int64_t timeout_ms) {
    if (rt_stdin_head < rt_stdin_tail) return true;
    if (timeout_ms < 0) timeout_ms = 0;
    if (timeout_ms > 60000) timeout_ms = 60000;
#if defined(_WIN32)
    HANDLE input = GetStdHandle(STD_INPUT_HANDLE);
    if (input == INVALID_HANDLE_VALUE || input == NULL) return false;
    return WaitForSingleObject(input, (DWORD)timeout_ms) == WAIT_OBJECT_0;
#else
    struct timespec deadline;
    if (clock_gettime(CLOCK_MONOTONIC, &deadline) != 0) return false;
    int64_t seconds_to_add = timeout_ms / 1000;
    long deadline_nsec = deadline.tv_nsec + (long)(timeout_ms % 1000) * 1000000L;
    if (deadline_nsec >= 1000000000L) {
        ++seconds_to_add;
        deadline_nsec -= 1000000000L;
    }
    int64_t deadline_sec_sum = (int64_t)deadline.tv_sec + seconds_to_add;
    deadline.tv_sec = (time_t)deadline_sec_sum;
    deadline.tv_nsec = deadline_nsec;

    struct pollfd pfd;
    pfd.fd = STDIN_FILENO;
    pfd.events = POLLIN;
    pfd.revents = 0;
    int wait_ms = (int)timeout_ms;
    for (;;) {
        int ready = poll(&pfd, 1, wait_ms);
        if (ready > 0) return (pfd.revents & (POLLIN | POLLHUP)) != 0;
        if (ready == 0) return false;
        if (errno != EINTR) return false;
        struct timespec now;
        if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) return false;
        int64_t remaining_ns =
            (int64_t)(deadline.tv_sec - now.tv_sec) * INT64_C(1000000000) +
            (int64_t)(deadline.tv_nsec - now.tv_nsec);
        if (remaining_ns <= 0) return false;
        wait_ms = (int)((remaining_ns + 999999) / 1000000);
    }
#endif
}

int64_t rt_term_read_timeout(int64_t max_len, int64_t timeout_ms) {
    if (max_len <= 0) return rt_string_new(NULL, 0);
    if (rt_stdin_head >= rt_stdin_tail) {
        if (!rt_term_poll(timeout_ms)) return rt_string_new(NULL, 0);
#if defined(_WIN32)
        HANDLE input = GetStdHandle(STD_INPUT_HANDLE);
        if (input == INVALID_HANDLE_VALUE || input == NULL) return rt_string_new(NULL, 0);
        DWORD read_count = 0;
        if (!ReadFile(input, rt_stdin_buf, sizeof(rt_stdin_buf), &read_count, NULL) || read_count == 0) {
            return rt_string_new(NULL, 0);
        }
        rt_stdin_head = 0;
        rt_stdin_tail = (size_t)read_count;
#else
        ssize_t read_count;
        do {
            read_count = read(STDIN_FILENO, rt_stdin_buf, sizeof(rt_stdin_buf));
        } while (read_count < 0 && errno == EINTR);
        if (read_count <= 0) {
            rt_stdin_head = 0;
            rt_stdin_tail = 0;
            return rt_string_new(NULL, 0);
        }
        rt_stdin_head = 0;
        rt_stdin_tail = (size_t)read_count;
#endif
    }
    size_t avail = rt_stdin_tail - rt_stdin_head;
    size_t take = ((uint64_t)max_len < (uint64_t)avail) ? (size_t)max_len : avail;
    int64_t out = rt_string_new((const uint8_t*)(rt_stdin_buf + rt_stdin_head), (uint64_t)take);
    rt_stdin_head += take;
    return out;
}
