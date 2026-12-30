// Prints the peer address that the C runtime gives for real connections. The
// port is printed as P. Built and run by tcp_peer_address_spec.spl.
#include <arpa/inet.h>
#include <netinet/in.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

int64_t rt_io_tcp_peer_addr(int64_t fd);
int64_t rt_string_len(int64_t value);
const uint8_t* rt_string_data(int64_t value);

static socklen_t address(struct sockaddr_storage* out, const char* host, uint16_t port) {
    memset(out, 0, sizeof *out);
    if (strchr(host, ':')) {
        struct sockaddr_in6* six = (struct sockaddr_in6*)out;
        six->sin6_family = AF_INET6;
        six->sin6_port = port;
        inet_pton(AF_INET6, host, &six->sin6_addr);
        return sizeof *six;
    }
    struct sockaddr_in* four = (struct sockaddr_in*)out;
    four->sin_family = AF_INET;
    four->sin_port = port;
    inet_pton(AF_INET, host, &four->sin_addr);
    return sizeof *four;
}

static int show(const char* listen_on, const char* connect_to) {
    struct sockaddr_storage at;
    int off = 0;
    socklen_t len = address(&at, listen_on, 0);
    int listener = socket(at.ss_family, SOCK_STREAM, 0);
    if (at.ss_family == AF_INET6) setsockopt(listener, IPPROTO_IPV6, IPV6_V6ONLY, &off, sizeof off);
    if (bind(listener, (struct sockaddr*)&at, len) || listen(listener, 1)) return perror(listen_on), 1;
    getsockname(listener, (struct sockaddr*)&at, &len);
    // The port is at the same place in both address types.
    len = address(&at, connect_to, ((struct sockaddr_in*)&at)->sin_port);
    int client = socket(at.ss_family, SOCK_STREAM, 0);
    if (connect(client, (struct sockaddr*)&at, len)) return perror(connect_to), 1;
    len = sizeof at;
    getsockname(client, (struct sockaddr*)&at, &len);
    char port[8], text[96];
    snprintf(port, sizeof port, ":%d", ntohs(((struct sockaddr_in*)&at)->sin_port));
    int64_t peer = rt_io_tcp_peer_addr(accept(listener, NULL, NULL));
    snprintf(text, sizeof text, "%.*s", (int)rt_string_len(peer), (const char*)rt_string_data(peer));
    char* end = strrchr(text, ':');
    if (end && strcmp(end, port) == 0) strcpy(end, ":P");
    printf("%s -> %s\n", connect_to, text);
    close(client);
    close(listener);
    return 0;
}

int main(void) {
    return show("127.0.0.1", "127.0.0.1") | show("::1", "::1") | show("::", "127.0.0.1");
}
