#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

static int64_t sum_buf(const uint8_t *p, size_t n) {
    int64_t sum = 0;
    for (size_t i = 0; i < n; i++) sum = (sum + p[i]) % 2147483647;
    return sum;
}
int main(void) {
    const char *path = getenv("BENCH_IO_FILE");
    if (!path || !*path) path = "/tmp/simple_bench_mmap_fallback.txt";
    int64_t mmap_chk = 0, read_chk = 0;
    for (int r = 0; r < 5; r++) {
        int fd = open(path, O_RDONLY);
        struct stat st;
        fstat(fd, &st);
        size_t sz = (size_t)st.st_size;
        void *mp = mmap(NULL, sz, PROT_READ, MAP_PRIVATE, fd, 0);
        mmap_chk = (mmap_chk + sum_buf((const uint8_t *)mp, sz)) % 2147483647;
        munmap(mp, sz);
        close(fd);

        fd = open(path, O_RDONLY);
        uint8_t *buf = malloc(sz);
        size_t off = 0;
        while (off < sz) {
            ssize_t n = read(fd, buf + off, sz - off);
            if (n <= 0) break;
            off += (size_t)n;
        }
        read_chk = (read_chk + sum_buf(buf, off)) % 2147483647;
        free(buf);
        close(fd);
    }
    printf("file_io=%lld,%lld\n", (long long)mmap_chk, (long long)read_chk);
    return 0;
}
