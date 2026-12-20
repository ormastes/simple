/* Standalone C unit test for async_driver.c + async_macos.c (kqueue + threadpool).
 * Exercises create/backend_name/open/write/read/short-read/missing-file/batch/close
 * and >128 ops to verify zero kd->ops leakage and prompt EVFILT_USER wakeup.
 */
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "async_driver.h"

/* Unused by flat C test assertions (async_driver.c references rt_string_new/spl_array_* for Simple text wrappers). */
typedef struct SplArray SplArray;
SplArray* spl_array_new(void) { return NULL; }
void spl_array_push_i64(SplArray* a, int64_t n) { (void)a; (void)n; }
int64_t rt_string_new(const char* ptr, int64_t len) { (void)ptr; (void)len; return 0; }

static void wait_one(int64_t h, int64_t expected_id, int64_t* out_res) {
    int64_t n = rt_driver_flush(h);
    assert(n >= 0);
    int64_t got = rt_driver_poll(h, 1, 1000);
    assert(got == 1);
    assert(rt_driver_poll_id(h, 0) == expected_id);
    if (out_res) *out_res = rt_driver_poll_result(h, 0);
}

int main(void) {
    int64_t h = rt_driver_create(64);
    assert(h >= 0);
    assert(strcmp(rt_driver_backend_name_ptr(h), "kqueue") == 0);

    char path_tmpl[] = "/tmp/async_macos_kq_XXXXXX";
    int tmp_fd = mkstemp(path_tmpl);
    assert(tmp_fd >= 0);
    close(tmp_fd);
    unlink(path_tmpl);

    int64_t op_open = rt_driver_submit_open(h, path_tmpl, (int64_t)strlen(path_tmpl), O_CREAT | O_RDWR, 0644);
    assert(op_open > 0);
    int64_t fd = -1;
    wait_one(h, op_open, &fd);
    assert(fd >= 0);

    const char* msg = "native kqueue bytes";
    int64_t op_w = rt_driver_submit_write(h, fd, msg, 19, 3);
    assert(op_w > 0);
    int64_t wres = -1;
    wait_one(h, op_w, &wres);
    assert(wres == 19);

    int64_t op_r = rt_driver_submit_read(h, fd, 19, 3);
    assert(op_r > 0);
    int64_t rres = -1;
    wait_one(h, op_r, &rres);
    assert(rres == 19);
    const uint8_t* rdata = rt_driver_poll_data_ptr(h, 0);
    assert(rdata && rt_driver_poll_data_len(h, 0) == 19 && memcmp(rdata, msg, 19) == 0);

    /* Short read past EOF (file size is 22, reading 32 from offset 10 yields 12 bytes "kqueue bytes") */
    int64_t op_short = rt_driver_submit_read(h, fd, 32, 10);
    assert(op_short > 0);
    int64_t sres = -1;
    wait_one(h, op_short, &sres);
    assert(sres == 12);
    const uint8_t* sdata = rt_driver_poll_data_ptr(h, 0);
    assert(sdata && rt_driver_poll_data_len(h, 0) == 12 && memcmp(sdata, "kqueue bytes", 12) == 0);

    /* Batched writes + poll(max=8, timeout=1000) */
    int64_t bw1 = rt_driver_submit_write(h, fd, "AAAA", 4, 0);
    int64_t bw2 = rt_driver_submit_write(h, fd, "BBBB", 4, 4);
    assert(bw1 > 0 && bw2 > 0);
    assert(rt_driver_flush(h) == 2);
    int64_t seen = 0;
    int got_bw1 = 0, got_bw2 = 0;
    while (seen < 2) {
        int64_t n = rt_driver_poll(h, 8, 1000);
        assert(n > 0);
        for (int64_t i = 0; i < n; i++) {
            int64_t cid = rt_driver_poll_id(h, i);
            int64_t cres = rt_driver_poll_result(h, i);
            assert(cres == 4);
            if (cid == bw1) got_bw1++;
            if (cid == bw2) got_bw2++;
        }
        seen += n;
    }
    assert(got_bw1 == 1 && got_bw2 == 1);

    /* Stale EVFILT_USER race: let two writes finish before polling (fast path returns
     * without draining kevent), then immediately read and assert poll waits promptly. */
    int64_t bw3 = rt_driver_submit_write(h, fd, "CCCC", 4, 0);
    int64_t bw4 = rt_driver_submit_write(h, fd, "DDDD", 4, 4);
    assert(bw3 > 0 && bw4 > 0);
    assert(rt_driver_flush(h) == 2);
    usleep(15000);
    assert(rt_driver_poll(h, 8, 1000) == 2);
    int64_t br_after = rt_driver_submit_read(h, fd, 8, 0);
    assert(br_after > 0);
    assert(rt_driver_flush(h) == 1);
    int64_t got_after = rt_driver_poll(h, 1, 1000);
    assert(got_after == 1 && rt_driver_poll_id(h, 0) == br_after);
    assert(rt_driver_poll_result(h, 0) == 8);
    const uint8_t* after_data = rt_driver_poll_data_ptr(h, 0);
    assert(after_data && memcmp(after_data, "CCCCDDDD", 8) == 0);

    /* >128 ops cycle proves kd->ops table does not leak slots */
    for (int i = 0; i < 140; i++) {
        int64_t op = rt_driver_submit_read(h, fd, 4, 0);
        assert(op > 0);
        int64_t res = -1;
        wait_one(h, op, &res);
        assert(res == 4);
    }

    int64_t op_c = rt_driver_submit_close(h, fd);
    assert(op_c > 0);
    int64_t cres = -1;
    wait_one(h, op_c, &cres);
    assert(cres == 0);

    /* Missing file returns -ENOENT */
    char missing_path[256];
    snprintf(missing_path, sizeof(missing_path), "%s.missing", path_tmpl);
    int64_t op_m = rt_driver_submit_open(h, missing_path, (int64_t)strlen(missing_path), O_RDONLY, 0);
    assert(op_m > 0);
    int64_t mres = 0;
    wait_one(h, op_m, &mres);
    assert(mres == -ENOENT);

    rt_driver_destroy(h);
    unlink(path_tmpl);
    puts("async_macos_kqueue_driver_test: PASS");
    return 0;
}
