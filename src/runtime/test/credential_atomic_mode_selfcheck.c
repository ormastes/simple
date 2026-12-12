/* Linux linker probes for credential_key_file_write_has_no_mode_argument_2026-08-08.
 * Inspect the real staging inode before writing and immediately before rename.
 * A final stat alone cannot detect write-then-chmod. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

int64_t rt_string_new(const uint8_t *, uint64_t);
int64_t rt_file_atomic_write_mode(int64_t, int64_t, int32_t);
FILE *__real_fdopen(int, const char *);
int __real_rename(const char *, const char *);

static struct stat staging;
static int opened, published;

FILE *__wrap_fdopen(int fd, const char *mode) {
    assert(fstat(fd, &staging) == 0);
    assert(staging.st_size == 0);
    assert((staging.st_mode & 0777) == 0600);
    opened++;
    return __real_fdopen(fd, mode);
}

int __wrap_rename(const char *source, const char *dest) {
    struct stat ready;
    assert(stat(source, &ready) == 0);
    assert(ready.st_dev == staging.st_dev && ready.st_ino == staging.st_ino);
    assert((ready.st_mode & 0777) == 0600 && ready.st_size == 7);
    published++;
    return __real_rename(source, dest);
}

int main(void) {
    char path[4096];
    int length = snprintf(path, sizeof(path), "%s/key", getenv("TMPDIR"));
    assert(length > 0 && (size_t)length < sizeof(path));
    int64_t key = rt_string_new((const uint8_t *)path, length);
    int64_t content = rt_string_new((const uint8_t *)"fixture", 7);
    umask(0);
    for (int run = 1; run <= 2; run++) {
        if (run == 2) assert(chmod(path, 0644) == 0);
        assert(rt_file_atomic_write_mode(key, content, 0600) == 1);
        assert(opened == run && published == run);
        struct stat final;
        assert(stat(path, &final) == 0 && (final.st_mode & 0777) == 0600);
        assert(final.st_dev == staging.st_dev && final.st_ino == staging.st_ino);
    }
    assert(unlink(path) == 0);
    puts("PASS credential atomic mode: creation and replacement");
    return 0;
}
