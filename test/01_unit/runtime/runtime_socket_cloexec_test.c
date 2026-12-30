/* Bug child_process_inherits_http_server_sockets_2026-12-23.
 * A child started with rt_process_run_bounded must not hold the sockets the
 * runtime made for a server: the listener, an accepted connection, a
 * pre-bind socket, a UDP socket, an outgoing connection.
 * Two kinds of evidence: the child lists its own descriptors (compared by
 * socket inode with the parent's), and, while the child still runs, closing
 * the parent's sockets must give the peer EOF and free the port. */
#include "runtime.h"
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

static int64_t text(const char* s) { return rt_string_new((const uint8_t*)s, strlen(s)); }

static int port_of(int fd) {
    struct sockaddr_in sa;
    socklen_t len = sizeof(sa);
    if (getsockname(fd, (struct sockaddr*)&sa, &len) != 0) return -1;
    return ntohs(sa.sin_port);
}

/* "socket:[inode]" of one of our descriptors. */
static void link_of(int fd, char* out, size_t cap) {
    char path[64];
    snprintf(path, sizeof(path), "/proc/self/fd/%d", fd);
    ssize_t n = readlink(path, out, cap - 1);
    out[n > 0 ? n : 0] = '\0';
}

static int test_client(int port) {
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof(sa));
    sa.sin_family = AF_INET;
    sa.sin_port = htons((uint16_t)port);
    sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (fd >= 0 && connect(fd, (struct sockaddr*)&sa, sizeof(sa)) != 0) { close(fd); return -1; }
    return fd;
}

static void sleep_ms(long ms) {
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, NULL);
}

struct during_child {
    int listener, accepted, client, port;
    int peer_saw_eof, port_refused;
};

/* Runs while the child sleeps. Plain syscalls only. */
static void* close_while_child_runs(void* arg) {
    struct during_child* d = (struct during_child*)arg;
    sleep_ms(700);
    close(d->accepted);
    struct pollfd pfd = { d->client, POLLIN, 0 };
    char byte;
    d->peer_saw_eof = poll(&pfd, 1, 500) == 1 && read(d->client, &byte, 1) == 0;
    close(d->listener);
    int again = test_client(d->port);
    d->port_refused = again < 0 && errno == ECONNREFUSED;
    if (again >= 0) close(again);
    return NULL;
}

int main(void) {
    int listener = (int)rt_io_tcp_bind(text("127.0.0.1:0"));
    int port = port_of(listener);
    int client = test_client(port);
    int accepted = (int)rt_io_tcp_accept(listener);

    int listener2 = (int)rt_io_tcp_socket_create(0);
    if (!rt_io_tcp_bind_fd(listener2, text("127.0.0.1:0")) || !rt_io_tcp_listen(listener2, 8)) return 2;
    int client2 = test_client(port_of(listener2));
    int accepted2 = (int)rt_io_tcp_accept_timeout(listener2, 2000);

    int udp = (int)rt_io_udp_bind(text("127.0.0.1:0"));
    char target[64];
    snprintf(target, sizeof(target), "127.0.0.1:%d", port_of(listener2));
    int outgoing = (int)rt_io_tcp_connect(text(target));
    int outgoing2 = (int)rt_io_tcp_connect_timeout(text(target), 2000);

    const char* names[] = {"rt_io_tcp_bind", "rt_io_tcp_accept", "rt_io_tcp_socket_create",
                           "rt_io_tcp_accept_timeout", "rt_io_udp_bind", "rt_io_tcp_connect",
                           "rt_io_tcp_connect_timeout"};
    int fds[] = {listener, accepted, listener2, accepted2, udp, outgoing, outgoing2};
    enum { COUNT = 7 };
    char links[COUNT][64];
    if (client < 0 || client2 < 0) { puts("ERROR - test client could not connect"); return 2; }
    for (int i = 0; i < COUNT; i++) {
        if (fds[i] < 0) { printf("ERROR - %s made no socket\n", names[i]); return 2; }
        link_of(fds[i], links[i], sizeof(links[i]));
        if (strncmp(links[i], "socket:[", 8) != 0) { printf("ERROR - %s: not a socket\n", names[i]); return 2; }
    }

    struct during_child during = { listener, accepted, client, port, 0, 0 };
    pthread_t helper;
    if (pthread_create(&helper, NULL, close_while_child_runs, &during) != 0) return 2;

    SplArray* args = rt_array_new(2);
    rt_array_push(args, text("-c"));
    rt_array_push(args, text("for f in /proc/$$/fd/*; do readlink \"$f\"; done; echo listed; sleep 2"));
    SplArray* result = rt_process_run_bounded("sh", 2, args, 20000, 65536);
    pthread_join(helper, NULL);
    const char* out = result ? (const char*)rt_string_data(rt_array_get(result, 0)) : NULL;
    if (!out || !strstr(out, "listed")) { puts("ERROR - the child did not list its descriptors"); return 2; }

    int leaked = 0;
    for (int i = 0; i < COUNT; i++) {
        int in_child = strstr(out, links[i]) != NULL;
        printf("%s: %s\n", names[i], in_child ? "INHERITED by the child" : "not in the child");
        leaked += in_child;
    }
    printf("peer of the accepted connection, closed while the child ran: %s\n",
           during.peer_saw_eof ? "EOF" : "STILL OPEN");
    printf("port of the closed listener while the child ran: %s\n",
           during.port_refused ? "refused" : "STILL ACCEPTS");
    printf("%d of %d sockets inherited\n", leaked, COUNT);
    puts(leaked == 0 && during.peer_saw_eof && during.port_refused ? "ok" : "bad");
    return 0;
}
