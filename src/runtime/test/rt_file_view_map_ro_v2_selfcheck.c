#define _POSIX_C_SOURCE 200809L
#include "../runtime.h"

#include <assert.h>
#include <dirent.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef struct {
    const uint8_t *data;
    int64_t len;
} TestText;

const uint8_t *rt_string_data(int64_t value) {
    if (value == 0 || value == 3) return NULL;
    return ((const TestText *)(uintptr_t)value)->data;
}

int64_t rt_string_len(int64_t value) {
    if (value == 0 || value == 3) return -1;
    return ((const TestText *)(uintptr_t)value)->len;
}

int64_t rt_string_new(const uint8_t *bytes, uint64_t len) {
    if (len > (uint64_t)INT64_MAX) return 3;
    TestText *t = (TestText *)malloc(sizeof(TestText));
    if (!t) return 3;
    uint8_t *copy = (uint8_t *)malloc((size_t)len + 1u);
    if (!copy) {
        free(t);
        return 3;
    }
    if (len > 0 && bytes) memcpy(copy, bytes, (size_t)len);
    copy[len] = 0;
    t->data = copy;
    t->len = (int64_t)len;
    return (int64_t)(uintptr_t)t;
}

static void free_test_text(int64_t value) {
    if (value == 0 || value == 3) return;
    TestText *t = (TestText *)(uintptr_t)value;
    free((void *)(uintptr_t)t->data);
    free(t);
}

SplArray *rt_array_new(int64_t cap) {
    SplArray *a = (SplArray *)calloc(1, sizeof(*a));
    if (!a) return NULL;
    a->cap = cap;
    a->items = cap ? (SplValue *)calloc((size_t)cap, sizeof(*a->items)) : NULL;
    if (cap && !a->items) {
        free(a);
        return NULL;
    }
    return a;
}

SplArray *rt_byte_array_new_len(uint64_t len) {
    if (len > (uint64_t)INT64_MAX) return NULL;
    SplArray *array = rt_array_new((int64_t)len);
    if (array) array->len = (int64_t)len;
    return array;
}

void rt_array_free(SplArray *a) {
    if (a) {
        free(a->items);
        free(a);
    }
}

int8_t rt_array_push(SplArray *a, int64_t value) {
    if (!a || a->len >= a->cap) return 0;
    a->items[a->len++].as_int = value;
    return 1;
}

int8_t rt_array_set(SplArray *a, int64_t idx, int64_t value) {
    if (!a || idx < 0 || idx >= a->len) return 0;
    a->items[idx].as_int = value;
    return 1;
}

static TestText make_stack_text(const char *s) {
    TestText t = {(const uint8_t *)s, (int64_t)strlen(s)};
    return t;
}

static int64_t tval(const TestText *t) { return (int64_t)(uintptr_t)t; }

static int write_exact_file(const char *path, const void *data, size_t len) {
    int fd = open(path, O_CREAT | O_TRUNC | O_WRONLY, 0600);
    if (fd < 0) return -1;
    const uint8_t *p = (const uint8_t *)data;
    size_t done = 0;
    while (done < len) {
        ssize_t n = write(fd, p + done, len - done);
        if (n <= 0) {
            close(fd);
            return -1;
        }
        done += (size_t)n;
    }
    return close(fd) == 0 ? 0 : -1;
}

static int count_open_fds(void) {
    DIR *d = opendir("/proc/self/fd");
    if (!d) return -1;
    int dfd = dirfd(d);
    int count = 0;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
        char *end = NULL;
        long fd_num = strtol(ent->d_name, &end, 10);
        if (end && *end == 0 && fd_num != (long)dfd) count++;
    }
    closedir(d);
    return count;
}

static void assert_utf8_eq(int64_t raw, const char *expected, size_t expected_len) {
    assert(raw != 3 && raw != 0);
    assert(rt_string_len(raw) == (int64_t)expected_len);
    const uint8_t *data = rt_string_data(raw);
    assert(data != NULL);
    assert(memcmp(data, expected, expected_len) == 0);
    free_test_text(raw);
}

static void assert_slice_eq(int64_t raw, const uint8_t *expected, size_t len) {
    assert(raw != 3);
    SplArray *bytes = (SplArray *)(uintptr_t)raw;
    assert(bytes && (size_t)bytes->len == len);
    for (size_t i = 0; i < len; ++i) {
        assert((uint8_t)(bytes->items[i].as_int >> 3) == expected[i]);
    }
    rt_array_free(bytes);
}

typedef struct {
    int64_t ro_h;
    int thread_idx;
    size_t file_size;
    const char *ascii_str;
    size_t ascii_len;
    const char *mb_str;
    size_t mb_len;
} ReaderThreadArg;

static void *reader_worker(void *arg_raw) {
    const ReaderThreadArg *arg = (const ReaderThreadArg *)arg_raw;
    for (int iter = 0; iter < 500; ++iter) {
        assert(rt_file_view_map_ro_size_v1(arg->ro_h) == (int64_t)arg->file_size);
        assert(rt_file_view_map_ro_read_u32_le_v1(arg->ro_h, 0) == 0x32545046LL);
        assert(rt_file_view_map_ro_read_u64_le_v1(arg->ro_h, 8) == 0x0102030405060708LL);
        assert((uint64_t)rt_file_view_map_ro_read_u64_le_v1(arg->ro_h, 16) == 0xCAFEBABEDEADBEEFULL);

        int64_t s_ascii = rt_file_view_map_ro_read_utf8_v1(arg->ro_h, 24, (uint64_t)arg->ascii_len);
        assert_utf8_eq(s_ascii, arg->ascii_str, arg->ascii_len);

        int64_t s_mb = rt_file_view_map_ro_read_utf8_v1(arg->ro_h, 40, (uint64_t)arg->mb_len);
        assert_utf8_eq(s_mb, arg->mb_str, arg->mb_len);

        int64_t sl = rt_file_view_map_ro_read_slice_v1(arg->ro_h, 0, 4);
        assert_slice_eq(sl, (const uint8_t *)"FPT2", 4);

        /* Fail-closed checks under concurrent readers. */
        assert(rt_file_view_map_ro_read_utf8_v1(arg->ro_h, 56, 4) == 3);
        assert(rt_file_view_map_ro_read_utf8_v1(arg->ro_h, arg->file_size, 1) == 3);
        assert(rt_file_view_map_ro_read_u64_le_v1(arg->ro_h, arg->file_size - 7) == -1);
    }
    return NULL;
}

int main(void) {
    char tmpl[] = "/tmp/simple-map-ro-v2-XXXXXX";
    char *root = mkdtemp(tmpl);
    assert(root != NULL);

    char data_path[512];
    snprintf(data_path, sizeof(data_path), "%s/slab.fpt2", root);

    /* Layout (88 bytes):
     * [0..4)   "FPT2" (0x32545046 LE)
     * [4..8)   version = 2
     * [8..16)  u64 = 0x0102030405060708
     * [16..24) u64 = 0xCAFEBABEDEADBEEF (high bit set!)
     * [24..36) ASCII "hello-ir-shm" (12B)
     * [36..40) padding 0
     * [40..50) UTF-8 "\xCE\xB1\xCE\xB2\xCE\xB3\xF0\x9F\xA6\x80" (10B: alpha beta gamma crab)
     * [50..56) padding 0
     * [56..60) invalid UTF-8: lone continuation + overlong + surrogate prefix
     * [60..64) invalid UTF-8: surrogate U+D800 (ED A0 80) + 0x00
     * [64..68) invalid UTF-8: > U+10FFFF (F4 90 80 80)
     * [68..72) invalid UTF-8: overlong 2-byte NUL (C0 80) + 0x00 0x00
     * [72..80) u64 = 0x8000000000000001
     * [80..88) all-0xFF u64 = 0xFFFFFFFFFFFFFFFF (-1LL)
     */
    const char *ascii_str = "hello-ir-shm";
    const char *mb_str = "\xCE\xB1\xCE\xB2\xCE\xB3\xF0\x9F\xA6\x80";
    uint8_t payload[88];
    memset(payload, 0, sizeof(payload));
    memcpy(payload + 0, "FPT2", 4);
    payload[4] = 2;
    for (int i = 0; i < 8; ++i) payload[8 + i] = (uint8_t)(8 - i);
    const uint8_t deadbeef[8] = {0xEF, 0xBE, 0xAD, 0xDE, 0xBE, 0xBA, 0xFE, 0xCA};
    memcpy(payload + 16, deadbeef, 8);
    memcpy(payload + 24, ascii_str, 12);
    memcpy(payload + 40, mb_str, 10);
    payload[56] = 0x80; payload[57] = 0xC0; payload[58] = 0x80; payload[59] = 0xFF;
    payload[60] = 0xED; payload[61] = 0xA0; payload[62] = 0x80; payload[63] = 0x00;
    payload[64] = 0xF4; payload[65] = 0x90; payload[66] = 0x80; payload[67] = 0x80;
    payload[68] = 0xC0; payload[69] = 0x80;
    payload[72] = 0x01; payload[79] = 0x80;
    memset(payload + 80, 0xFF, 8);

    assert(write_exact_file(data_path, payload, sizeof(payload)) == 0);

    TestText root_t = make_stack_text(root);
    TestText rel_t = make_stack_text("slab.fpt2");

    /* 1. Verify u64_le + utf8 + invalid UTF-8 + bounds on single mapped handle. */
    int64_t fd_h = rt_file_view_open_beneath_no_follow_v1(tval(&root_t), tval(&rel_t));
    assert(fd_h > 0);
    int64_t ro_h = rt_file_view_map_ro_open_v1(fd_h);
    assert(ro_h > 0);
    assert(rt_file_view_close_v1(fd_h) == 1);

    assert(rt_file_view_map_ro_size_v1(ro_h) == 88);
    assert(rt_file_view_map_ro_read_u64_le_v1(ro_h, 8) == 0x0102030405060708LL);
    assert((uint64_t)rt_file_view_map_ro_read_u64_le_v1(ro_h, 16) == 0xCAFEBABEDEADBEEFULL);
    assert((uint64_t)rt_file_view_map_ro_read_u64_le_v1(ro_h, 72) == 0x8000000000000001ULL);
    assert(rt_file_view_map_ro_read_u64_le_v1(ro_h, 80) == -1LL);
    assert(rt_file_view_map_ro_size_v1(ro_h) == 88);
    assert(rt_file_view_map_ro_read_u64_le_v1(ro_h, 81) == -1);
    assert(rt_file_view_map_ro_read_u64_le_v1(ro_h, 88) == -1);
    assert(rt_file_view_map_ro_read_u64_le_v1(ro_h, UINT64_MAX - 3) == -1);

    assert_utf8_eq(rt_file_view_map_ro_read_utf8_v1(ro_h, 24, 12), ascii_str, 12);
    assert_utf8_eq(rt_file_view_map_ro_read_utf8_v1(ro_h, 40, 10), mb_str, 10);
    assert_utf8_eq(rt_file_view_map_ro_read_utf8_v1(ro_h, 88, 0), "", 0);

    /* Fail-closed UTF-8 invalid & OOB checks. */
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, 89, 0) == 3);
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, 83, 6) == 3);
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, UINT64_MAX, 1) == 3);
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, 0, UINT64_MAX) == 3);
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, 56, 1) == 3);   /* lone 0x80 */
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, 57, 2) == 3);   /* overlong C0 80 */
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, 60, 3) == 3);   /* surrogate ED A0 80 */
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, 64, 4) == 3);   /* > U+10FFFF */
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, 68, 2) == 3);   /* overlong C0 80 */
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, 46, 3) == 3);   /* truncated 4-byte emoji */

    /* 2. Multi-threaded concurrent rwlock reads (8 threads x 500 iterations) + throughput. */
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    pthread_t threads[8];
    ReaderThreadArg args[8];
    for (int i = 0; i < 8; ++i) {
        args[i].ro_h = ro_h;
        args[i].thread_idx = i;
        args[i].file_size = sizeof(payload);
        args[i].ascii_str = ascii_str;
        args[i].ascii_len = 12;
        args[i].mb_str = mb_str;
        args[i].mb_len = 10;
        assert(pthread_create(&threads[i], NULL, reader_worker, &args[i]) == 0);
    }
    for (int i = 0; i < 8; ++i) {
        assert(pthread_join(threads[i], NULL) == 0);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed_s = (double)(t1.tv_sec - t0.tv_sec) +
                       (double)(t1.tv_nsec - t0.tv_nsec) / 1e9;
    if (elapsed_s <= 0.0) elapsed_s = 1e-9;
    /* 8 threads * 500 iters * 9 map_ro calls/iter = 36000 concurrent rwlock reads */
    printf("concurrent_rwlock_reads: ops=36000 threads=8 elapsed_ms=%.3f ops_per_sec=%.0f\n",
           elapsed_s * 1000.0, 36000.0 / elapsed_s);

    /* 3. fork() MAP_SHARED read parity across u32, u64, utf8, plus multi-threaded atfork check. */
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        if (rt_file_view_map_ro_size_v1(ro_h) != 88) _exit(10);
        if (rt_file_view_map_ro_read_u32_le_v1(ro_h, 0) != 0x32545046LL) _exit(11);
        if (rt_file_view_map_ro_read_u64_le_v1(ro_h, 8) != 0x0102030405060708LL) _exit(12);
        if (rt_file_view_map_ro_read_u64_le_v1(ro_h, 80) != -1LL) _exit(16);
        int64_t cs = rt_file_view_map_ro_read_utf8_v1(ro_h, 40, 10);
        if (cs == 3 || rt_string_len(cs) != 10) _exit(13);
        if (memcmp(rt_string_data(cs), mb_str, 10) != 0) _exit(14);
        free_test_text(cs);
        if (rt_file_view_map_ro_read_utf8_v1(ro_h, 60, 3) != 3) _exit(15);
        _exit(0);
    }
    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);

    {
        /* Fork while 4 background threads actively hold/release rwlock reads. */
        pthread_t bg[4];
        ReaderThreadArg bg_args[4];
        for (int i = 0; i < 4; ++i) {
            bg_args[i] = args[i];
            assert(pthread_create(&bg[i], NULL, reader_worker, &bg_args[i]) == 0);
        }
        pid_t mt_pid = fork();
        assert(mt_pid >= 0);
        if (mt_pid == 0) {
            if (rt_file_view_map_ro_size_v1(ro_h) != 88) _exit(20);
            if (rt_file_view_map_ro_read_u64_le_v1(ro_h, 8) != 0x0102030405060708LL) _exit(21);
            if (rt_file_view_map_ro_close_v1(ro_h) != 1) _exit(22);
            if (rt_file_view_map_ro_size_v1(ro_h) != -1) _exit(23);
            _exit(0);
        }
        int mt_status = 0;
        assert(waitpid(mt_pid, &mt_status, 0) == mt_pid);
        assert(WIFEXITED(mt_status) && WEXITSTATUS(mt_status) == 0);
        for (int i = 0; i < 4; ++i) {
            assert(pthread_join(bg[i], NULL) == 0);
        }
    }

    assert(rt_file_view_map_ro_close_v1(ro_h) == 1);
    assert(rt_file_view_map_ro_read_u64_le_v1(ro_h, 8) == -1);
    assert(rt_file_view_map_ro_read_utf8_v1(ro_h, 24, 12) == 3);

    /* 4. Capacity > 256 (512+ and full 1024 simultaneous mapped handles) + stale generation check. */
    {
        int64_t handles[1024];
        for (int i = 0; i < 1024; ++i) {
            int64_t f = rt_file_view_open_beneath_no_follow_v1(tval(&root_t), tval(&rel_t));
            assert(f > 0);
            int64_t m = rt_file_view_map_ro_open_v1(f);
            assert(m > 0);
            assert(rt_file_view_close_v1(f) == 1);
            handles[i] = m;
        }
        /* Verify 512+ handles work simultaneously and slot 1025 fails cleanly. */
        assert(rt_file_view_map_ro_read_u64_le_v1(handles[0], 8) == 0x0102030405060708LL);
        assert(rt_file_view_map_ro_read_u64_le_v1(handles[512], 8) == 0x0102030405060708LL);
        assert(rt_file_view_map_ro_read_u64_le_v1(handles[1023], 8) == 0x0102030405060708LL);

        int64_t extra_f = rt_file_view_open_beneath_no_follow_v1(tval(&root_t), tval(&rel_t));
        assert(extra_f > 0);
        assert(rt_file_view_map_ro_open_v1(extra_f) == -1);
        assert(rt_file_view_close_v1(extra_f) == 1);

        for (int i = 0; i < 1024; ++i) {
            assert(rt_file_view_map_ro_close_v1(handles[i]) == 1);
        }

        /* Re-open slot 0 and verify old handle generation fails closed. */
        int64_t rf = rt_file_view_open_beneath_no_follow_v1(tval(&root_t), tval(&rel_t));
        assert(rf > 0);
        int64_t rm = rt_file_view_map_ro_open_v1(rf);
        assert(rm > 0);
        assert(rt_file_view_close_v1(rf) == 1);
        assert(rm != handles[0]);
        assert(rt_file_view_map_ro_size_v1(handles[0]) == -1);
        assert(rt_file_view_map_ro_read_u64_le_v1(handles[0], 8) == -1);
        assert(rt_file_view_map_ro_read_utf8_v1(handles[0], 24, 12) == 3);
        assert(rt_file_view_map_ro_close_v1(handles[0]) == 0);
        assert(rt_file_view_map_ro_size_v1(rm) == 88);
        assert(rt_file_view_map_ro_close_v1(rm) == 1);
    }

    /* 4b. 0-byte empty file mapping boundary. */
    {
        char empty_path[512];
        snprintf(empty_path, sizeof(empty_path), "%s/empty.fpt2", root);
        assert(write_exact_file(empty_path, "", 0) == 0);
        TestText empty_rel = make_stack_text("empty.fpt2");
        int64_t ef = rt_file_view_open_beneath_no_follow_v1(tval(&root_t), tval(&empty_rel));
        assert(ef > 0);
        int64_t em = rt_file_view_map_ro_open_v1(ef);
        assert(em > 0);
        assert(rt_file_view_close_v1(ef) == 1);
        assert(rt_file_view_map_ro_size_v1(em) == 0);
        assert(rt_file_view_map_ro_read_u32_le_v1(em, 0) == -1);
        assert(rt_file_view_map_ro_read_u64_le_v1(em, 0) == -1);
        assert_utf8_eq(rt_file_view_map_ro_read_utf8_v1(em, 0, 0), "", 0);
        assert(rt_file_view_map_ro_read_utf8_v1(em, 0, 1) == 3);
        assert(rt_file_view_map_ro_close_v1(em) == 1);
        assert(unlink(empty_path) == 0);
    }

    /* 5. 100-iteration open/close FD and slot leak check. */
    int before_fds = count_open_fds();
    assert(before_fds >= 0);
    for (int i = 0; i < 100; ++i) {
        int64_t f = rt_file_view_open_beneath_no_follow_v1(tval(&root_t), tval(&rel_t));
        assert(f > 0);
        int64_t m = rt_file_view_map_ro_open_v1(f);
        assert(m > 0);
        assert(rt_file_view_close_v1(f) == 1);
        assert(rt_file_view_map_ro_read_u32_le_v1(m, 0) == 0x32545046LL);
        assert(rt_file_view_map_ro_read_u64_le_v1(m, 8) == 0x0102030405060708LL);
        assert_utf8_eq(rt_file_view_map_ro_read_utf8_v1(m, 24, 12), ascii_str, 12);
        assert(rt_file_view_map_ro_read_utf8_v1(m, 60, 3) == 3);
        assert(rt_file_view_map_ro_close_v1(m) == 1);
    }
    int after_fds = count_open_fds();
    assert(after_fds == before_fds);

    assert(unlink(data_path) == 0);
    assert(rmdir(root) == 0);
    puts("rt_file_view_map_ro_v2_selfcheck: PASS");
    return 0;
}
