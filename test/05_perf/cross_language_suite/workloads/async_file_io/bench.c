#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct { int wid; const char *dir; int64_t sum; } Arg;

static void *worker(void *p) {
    Arg *a = (Arg *)p;
    char path[512];
    snprintf(path, sizeof(path), "%s/async_io_c_w%d.dat", a->dir, a->wid);
    char block[1024];
    memset(block, 'A', sizeof(block));
    int fd = open(path, O_CREAT | O_TRUNC | O_RDWR, 0644);
    for (int k = 0; k < 16; k++) {
        ssize_t w = write(fd, block, sizeof(block));
        (void)w;
    }
    lseek(fd, 0, SEEK_SET);
    uint8_t buf[16384];
    size_t off = 0;
    while (off < sizeof(buf)) {
        ssize_t n = read(fd, buf + off, sizeof(buf) - off);
        if (n <= 0) break;
        off += (size_t)n;
    }
    close(fd);
    unlink(path);
    int64_t s = 0;
    for (size_t i = 0; i < off; i++) s += buf[i];
    a->sum = s;
    return NULL;
}
int main(void) {
    const char *dir = getenv("BENCH_ASYNC_DIR");
    if (!dir || !*dir) dir = "/tmp";
    pthread_t th[4]; Arg args[4];
    for (int i = 0; i < 4; i++) { args[i].wid = i; args[i].dir = dir; args[i].sum = 0; pthread_create(&th[i], NULL, worker, &args[i]); }
    int64_t total = 0;
    for (int i = 0; i < 4; i++) { pthread_join(th[i], NULL); total += args[i].sum; }
    printf("async_io=%lld\n", (long long)total);
    return 0;
}
