#include <arpa/inet.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

typedef struct { int lfd; int iters; } SrvArg;

static int read_exact(int fd, char *buf, size_t n) {
    size_t off = 0;
    while (off < n) {
        ssize_t r = read(fd, buf + off, n - off);
        if (r <= 0) return -1;
        off += (size_t)r;
    }
    return 0;
}
static int write_exact(int fd, const char *buf, size_t n) {
    size_t off = 0;
    while (off < n) {
        ssize_t w = write(fd, buf + off, n - off);
        if (w <= 0) return -1;
        off += (size_t)w;
    }
    return 0;
}
static void *server_worker(void *p) {
    SrvArg *a = (SrvArg *)p;
    int cfd = accept(a->lfd, NULL, NULL);
    int one = 1;
    setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
    char buf[128];
    for (int i = 0; i < a->iters; i++) {
        if (read_exact(cfd, buf, 128) != 0) break;
        if (write_exact(cfd, buf, 128) != 0) break;
    }
    close(cfd);
    return NULL;
}
int main(void) {
    int lfd = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = 0;
    bind(lfd, (struct sockaddr *)&addr, sizeof(addr));
    listen(lfd, 8);
    socklen_t alen = sizeof(addr);
    getsockname(lfd, (struct sockaddr *)&addr, &alen);

    SrvArg arg = { lfd, 500 };
    pthread_t th;
    pthread_create(&th, NULL, server_worker, &arg);

    int cfd = socket(AF_INET, SOCK_STREAM, 0);
    connect(cfd, (struct sockaddr *)&addr, sizeof(addr));
    int one = 1;
    setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));

    char msg[128], rbuf[128];
    const char *hex = "0123456789abcdef";
    for (int i = 0; i < 127; i++) msg[i] = hex[i % 16];
    msg[127] = '\n';

    int64_t acc = 0;
    for (int i = 0; i < 500; i++) {
        write_exact(cfd, msg, 128);
        if (read_exact(cfd, rbuf, 128) == 0) acc += 128;
    }
    close(cfd);
    pthread_join(th, NULL);
    close(lfd);
    printf("tcp_echo=%lld\n", (long long)acc);
    return 0;
}
