/* rt_event_loop_* token/readiness contract (bugs 2026-11-28
 * c_epoll_token_table_process_wide + kqueue_poll_readwrite_two_events).
 *   - the token is per loop: one fd in two loops keeps each loop's token;
 *   - deregister + re-register replaces the token; an unknown fd reports fd;
 *   - a mode-2 fd that is both readable and writable is ONE entry, ready == 2
 *     (epoll and kqueue alike).
 * Uses real epoll/kqueue on a socketpair; FreeBSD needs -pthread to link it. Other platforms exit 77 (skip). */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include "../runtime_native.c"
#include <stdio.h>
/* Always evaluates: survives -DNDEBUG, unlike assert(). */
#define CHECK(c) do { if (!(c)) { fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #c); return 1; } } while (0)
#if !defined(__linux__) && !defined(__APPLE__) && !defined(__FreeBSD__) && !defined(_WIN32)
int main(void){return 77;}
#elif defined(_WIN32)
static int win32_socketpair(SOCKET sv[2]) {
    SOCKET listener = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
    if (listener == INVALID_SOCKET) return -1;
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = 0;
    if (bind(listener, (struct sockaddr*)&addr, (int)sizeof(addr)) != 0 ||
        listen(listener, 1) != 0) {
        closesocket(listener);
        return -1;
    }
    int addrlen = (int)sizeof(addr);
    if (getsockname(listener, (struct sockaddr*)&addr, &addrlen) != 0) {
        closesocket(listener);
        return -1;
    }
    SOCKET client = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
    if (client == INVALID_SOCKET) {
        closesocket(listener);
        return -1;
    }
    if (connect(client, (struct sockaddr*)&addr, (int)sizeof(addr)) != 0) {
        closesocket(client);
        closesocket(listener);
        return -1;
    }
    SOCKET server = accept(listener, NULL, NULL);
    closesocket(listener);
    if (server == INVALID_SOCKET) {
        closesocket(client);
        return -1;
    }
    sv[0] = server;
    sv[1] = client;
    return 0;
}

int main(void) {
    WSADATA wsa;
    CHECK(WSAStartup(MAKEWORD(2, 2), &wsa) == 0);
    SOCKET sv[2];
    CHECK(win32_socketpair(sv) == 0);
    CHECK(send(sv[1], "x", 1, 0) == 1); /* sv[0]: readable and writable */
    int64_t s0 = (int64_t)(uintptr_t)sv[0];
    int64_t s1 = (int64_t)(uintptr_t)sv[1];
    int64_t a = rt_event_loop_create(), b = rt_event_loop_create();
    CHECK(a > 0 && b > 0 && a != b);
    CHECK(rt_event_loop_register(a, s0, 0, 111, 0) == 1);
    CHECK(rt_event_loop_register(b, s0, 0, 222, 0) == 1);
    CHECK(rt_event_loop_poll(a, 8, 1000) == 1);
    CHECK(rt_event_loop_poll_get_fd(0) == s0 && rt_event_loop_poll_get_token(0) == 111);
    CHECK(rt_event_loop_poll(b, 8, 1000) == 1);
    CHECK(rt_event_loop_poll_get_token(0) == 222);
    CHECK(rt_event_loop_deregister(a, s0) == 1);
    CHECK(rt_event_loop_register(a, s0, 2, 333, 0) == 1);
    CHECK(rt_event_loop_poll(a, 8, 1000) == 1);
    CHECK(rt_event_loop_poll_get_ready(0) == 2 && rt_event_loop_poll_get_token(0) == 333);
    CHECK(rt_event_loop_poll(-1, 8, 0) == 0);
    /* write-only (mode 1) registration must be fully removed by deregister */
    CHECK(rt_event_loop_deregister(b, s0) == 1);
    CHECK(rt_event_loop_register(b, s1, 1, 444, 0) == 1);
    CHECK(rt_event_loop_deregister(b, s1) == 1);
    CHECK(rt_event_loop_poll(b, 8, 0) == 0);
    /* empty loop timeout wait must return 0 cleanly (not WSAEINVAL) */
    CHECK(rt_event_loop_poll(b, 8, 10) == 0);
    CHECK(rt_event_loop_close(a) == 1);
    CHECK(rt_event_loop_close(b) == 1);
    CHECK(rt_event_loop_close(-1) == 0);
    closesocket(sv[0]);
    closesocket(sv[1]);
    WSACleanup();
    return 0;
}
#else
#include <sys/socket.h>
#include <pthread.h>
static void* poll_other_loop(void* loop) {
    return (void*)(intptr_t)rt_event_loop_poll(*(int64_t*)loop, 8, 1000);
}
#if defined(__linux__)
#include <fcntl.h>
#include <sys/resource.h>
#endif
int main(void) {
    int sv[2];
    CHECK(socketpair(AF_UNIX, SOCK_STREAM, 0, sv) == 0);
    CHECK(write(sv[1], "x", 1) == 1); /* sv[0]: readable and writable */
    int64_t a = rt_event_loop_create(), b = rt_event_loop_create();
    CHECK(a >= 0 && b >= 0 && a != b);
    CHECK(rt_event_loop_register(a, sv[0], 0, 111, 0) == 1);
    CHECK(rt_event_loop_register(b, sv[0], 0, 222, 0) == 1);
    CHECK(rt_event_loop_poll(a, 8, 1000) == 1);
    CHECK(rt_event_loop_poll_get_fd(0) == sv[0] && rt_event_loop_poll_get_token(0) == 111);
    CHECK(rt_event_loop_poll(b, 8, 1000) == 1);
    CHECK(rt_event_loop_poll_get_token(0) == 222);
    /* a poll in another thread leaves the events of this one alone */
    pthread_t other;
    void* found = NULL;
    CHECK(pthread_create(&other, NULL, poll_other_loop, &a) == 0);
    CHECK(pthread_join(other, &found) == 0 && (intptr_t)found == 1);
    CHECK(rt_event_loop_poll_get_token(0) == 222);
    /* a negative timeout waits without a limit; no room for events is none */
    CHECK(rt_event_loop_poll(b, 8, -1) == 1);
    CHECK(rt_event_loop_poll(b, 0, 1000) == 0);
    CHECK(rt_event_loop_deregister(a, sv[0]) == 1);
    CHECK(rt_event_loop_register(a, sv[0], 2, 333, 0) == 1);
    CHECK(rt_event_loop_poll(a, 8, 1000) == 1);
    CHECK(rt_event_loop_poll_get_ready(0) == 2 && rt_event_loop_poll_get_token(0) == 333);
    CHECK(rt_event_loop_poll(-1, 8, 0) == 0);
    /* write-only (mode 1) registration must be fully removed by deregister */
    CHECK(rt_event_loop_deregister(b, sv[0]) == 1);
    CHECK(rt_event_loop_register(b, sv[1], 1, 444, 0) == 1);
    CHECK(rt_event_loop_deregister(b, sv[1]) == 1);
    CHECK(rt_event_loop_poll(b, 8, 0) == 0);
#if defined(__linux__)
    /* The old process-wide token table silently lost tokens above 65535. */
    const int high_fd_min = 65536;
    struct rlimit files;
    CHECK(getrlimit(RLIMIT_NOFILE, &files) == 0);
    if (files.rlim_cur > (rlim_t)high_fd_min) {
        int high = fcntl(sv[0], F_DUPFD_CLOEXEC, high_fd_min);
        CHECK(high >= high_fd_min);
        CHECK(rt_event_loop_register(b, high, 0, 555, 0) == 1);
        CHECK(rt_event_loop_poll(b, 8, 1000) == 1);
        CHECK(rt_event_loop_poll_get_fd(0) == high);
        CHECK(rt_event_loop_poll_get_token(0) == 555);
        CHECK(rt_event_loop_deregister(b, high) == 1);
        close(high);
    } else {
        fprintf(stderr, "SKIP high-fd epoll token case: RLIMIT_NOFILE <= %d\n",
                high_fd_min);
    }
#endif
    CHECK(rt_event_loop_close(a) == 1); /* bool ABI: true on success */
    CHECK(rt_event_loop_close(b) == 1);
    CHECK(rt_event_loop_close(-1) == 0);
    close(sv[0]);
    close(sv[1]);
    return 0;
}
#endif
