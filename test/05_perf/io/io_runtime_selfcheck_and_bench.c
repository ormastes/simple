#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#include "async_driver.h"

/* ---- Runtime stubs required by runtime_terminal.c & async_driver.c ---- */
typedef struct SplArray SplArray;
SplArray* spl_array_new(void) { return NULL; }
void spl_array_push_i64(SplArray* a, int64_t n) { (void)a; (void)n; }
int64_t rt_string_new(const uint8_t* bytes, uint64_t len) {
    (void)bytes; (void)len;
    return 0;
}
const uint8_t* rt_string_data(int64_t s) { (void)s; return NULL; }
int64_t rt_string_len(int64_t s) { (void)s; return 0; }
int64_t rt_tuple_new(int64_t len) { (void)len; return 1; }
bool rt_tuple_set(int64_t tuple, int64_t idx, int64_t val) {
    (void)tuple; (void)idx; (void)val; return true;
}
int64_t rt_value_int(int64_t v) { return v; }
int64_t rt_allocation_owner_identity_v1(void) { return 0; }
int64_t rt_tuple_len(int64_t tuple) { (void)tuple; return -1; }
int64_t rt_tuple_get(int64_t tuple, int64_t idx) { (void)tuple; (void)idx; return 0; }
int64_t rt_rc_count(int64_t value) { (void)value; return -1; }

/* ---- runtime_terminal.c exports ---- */
int64_t spl_terminal_write_buf(const uint8_t* bytes, int64_t len);
bool    spl_terminal_flush_stdout(void);
int64_t spl_terminal_buffered_len(void);
int64_t rt_stdin_read_byte(void);
int64_t spl_stdin_buffered_available(void);
void    spl_stdin_reset_buffer(void);

/* ---- rdma_verbs.c exports ---- */
int64_t spl_rdma_probe_devices(void);
int64_t spl_rdma_has_verbs_library(void);
int64_t spl_rdma_has_rdmacm_library(void);
int64_t spl_rdma_alloc_pd(int64_t dev_index);
bool    spl_rdma_dealloc_pd(int64_t pd_handle);
int64_t spl_rdma_pd_is_hardware(int64_t pd_handle);
int64_t spl_rdma_reg_mr(int64_t pd_handle, int64_t addr, int64_t len, int64_t access);
bool    spl_rdma_dereg_mr(int64_t mr_handle);
int64_t spl_rdma_mr_lkey(int64_t mr_handle);
int64_t spl_rdma_mr_rkey(int64_t mr_handle);
int64_t spl_rdma_create_cq(int64_t pd_handle, int64_t cqe);
bool    spl_rdma_destroy_cq(int64_t cq_handle);
int64_t spl_rdma_create_qp(int64_t pd_handle, int64_t send_cq, int64_t recv_cq, int64_t max_wr);
bool    spl_rdma_destroy_qp(int64_t qp_handle);
bool    spl_rdma_connect_loopback(int64_t qp_a, int64_t qp_b);
int64_t spl_rdma_post_recv(int64_t qp_handle, int64_t wr_id, int64_t mr_handle, int64_t offset, int64_t len);
int64_t spl_rdma_post_send(int64_t qp_handle, int64_t wr_id, int64_t mr_handle, int64_t offset, int64_t len);
int64_t spl_rdma_poll_cq(int64_t cq_handle, int64_t max_entries);
int64_t spl_rdma_poll_wr_id(int64_t cq_handle, int64_t index);
int64_t spl_rdma_poll_byte_len(int64_t cq_handle, int64_t index);
int64_t spl_rdma_poll_status(int64_t cq_handle, int64_t index);

#define CHECK(c) do { \
    if (!(c)) { \
        fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #c); \
        exit(1); \
    } \
} while (0)

static int64_t now_us(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000LL + (int64_t)ts.tv_nsec / 1000LL;
}

static void* thread_driver_alloc_worker(void* arg) {
    (void)arg;
    for (int i = 0; i < 16; i++) {
        int64_t h = rt_driver_create(32);
        CHECK(h >= 0);
        rt_driver_destroy(h);
    }
    return NULL;
}

static void test_driver_slot_thread_safety(void) {
    pthread_t threads[4];
    for (int i = 0; i < 4; i++) {
        CHECK(pthread_create(&threads[i], NULL, thread_driver_alloc_worker, NULL) == 0);
    }
    for (int i = 0; i < 4; i++) {
        pthread_join(threads[i], NULL);
    }
    printf("driver_slot_thread_safety: PASS\n");
}

static void bench_driver_net_and_file(const char* label, spl_driver* d) {
    const spl_driver_vtable* v = d->vtable;
    int sv[2];
    CHECK(socketpair(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0, sv) == 0);

    const int iters = 2000;
    const int batch = 16;
    char msg[64];
    memset(msg, 'A', sizeof(msg));

    /* Batched loopback echo */
    int64_t t0 = now_us();
    for (int r = 0; r < iters / batch; r++) {
        for (int b = 0; b < batch; b++) {
            CHECK(v->submit_send(d, sv[0], msg, sizeof(msg)) > 0);
            CHECK(v->submit_recv(d, sv[1], sizeof(msg)) > 0);
        }
        v->flush(d);
        int done = 0;
        while (done < batch * 2) {
            spl_completion out[64];
            int64_t n = v->poll(d, out, 64, 100);
            CHECK(n >= 0);
            for (int64_t k = 0; k < n; k++) {
                CHECK(out[k].result > 0);
                free(out[k].data);
            }
            done += (int)n;
        }
    }
    int64_t net_us = now_us() - t0;

    /* File read + eventfd wakeup latency check */
    char path[] = "/tmp/spl_perf_io_XXXXXX";
    int fd = mkstemp(path);
    CHECK(fd >= 0);
    unlink(path);
    char fbuf[4096];
    memset(fbuf, 'F', sizeof(fbuf));
    CHECK(write(fd, fbuf, sizeof(fbuf)) == (ssize_t)sizeof(fbuf));

    int64_t f0 = now_us();
    int64_t rop = v->submit_read(d, fd, sizeof(fbuf), 0);
    CHECK(rop > 0);
    v->flush(d);
    spl_completion fc = {0};
    int64_t got = 0;
    while (got == 0) {
        got = v->poll(d, &fc, 1, 1000);
        CHECK(got >= 0);
    }
    int64_t file_wake_us = now_us() - f0;
    CHECK(fc.id == rop && fc.result == (int64_t)sizeof(fbuf));
    free(fc.data);

    close(fd);
    close(sv[0]);
    close(sv[1]);

    printf("driver_bench[%s]: %d net ops in %lld us (%.0f ops/s), file_wake=%lld us\n",
           label, iters * 2, (long long)net_us,
           (double)(iters * 2) * 1000000.0 / (double)(net_us > 0 ? net_us : 1),
           (long long)file_wake_us);
}

typedef struct {
    int fd;
    size_t total;
} pipe_drain_arg;

static void* pipe_drain_thread(void* p) {
    pipe_drain_arg* a = (pipe_drain_arg*)p;
    uint8_t drain[16384];
    for (;;) {
        ssize_t n = read(a->fd, drain, sizeof(drain));
        if (n <= 0) break;
        a->total += (size_t)n;
    }
    return NULL;
}

static void test_and_bench_terminal(void) {
    int saved_out = dup(STDOUT_FILENO);
    int saved_in  = dup(STDIN_FILENO);
    CHECK(saved_out >= 0 && saved_in >= 0);

    int out_pipe[2], in_pipe[2];
    CHECK(pipe(out_pipe) == 0);
    CHECK(pipe(in_pipe) == 0);
    CHECK(dup2(out_pipe[1], STDOUT_FILENO) >= 0);
    CHECK(dup2(in_pipe[0], STDIN_FILENO) >= 0);
    close(out_pipe[1]);
    close(in_pipe[0]);

    pipe_drain_arg drain_arg = { out_pipe[0], 0 };
    pthread_t drain_th;
    CHECK(pthread_create(&drain_th, NULL, pipe_drain_thread, &drain_arg) == 0);

    /* 1. Test buffered stdout + writev overflow (> 64 KiB) */
    spl_stdin_reset_buffer();
    const char* seq = "\x1b[1;1H\x1b[32mCELL\x1b[0m";
    size_t seq_len = strlen(seq);
    int64_t t0 = now_us();
    for (int i = 0; i < 2000; i++) {
        CHECK(spl_terminal_write_buf((const uint8_t*)seq, (int64_t)seq_len) == (int64_t)seq_len);
    }
    /* Test writev path: stage 100 bytes then write 70 KiB directly */
    CHECK(spl_terminal_write_buf((const uint8_t*)"HEAD", 4) == 4);
    size_t big_len = 70000;
    uint8_t* big = (uint8_t*)malloc(big_len);
    CHECK(big != NULL);
    memset(big, 'Z', big_len);
    CHECK(spl_terminal_write_buf(big, (int64_t)big_len) == (int64_t)big_len);
    CHECK(spl_terminal_flush_stdout());
    int64_t term_us = now_us() - t0;
    CHECK(spl_terminal_buffered_len() == 0);

    /* Close write end (STDOUT_FILENO) so reader thread sees EOF */
    size_t expected = 2000 * seq_len + 4 + big_len;
    close(STDOUT_FILENO);
    pthread_join(drain_th, NULL);
    close(out_pipe[0]);
    CHECK(drain_arg.total == expected);
    free(big);

    /* 2. Test 4 KiB buffered stdin chunk read */
    uint8_t in_data[8192];
    for (size_t i = 0; i < sizeof(in_data); i++) {
        in_data[i] = (uint8_t)(i & 0xFF);
    }
    CHECK(write(in_pipe[1], in_data, sizeof(in_data)) == (ssize_t)sizeof(in_data));
    close(in_pipe[1]);

    int64_t b0 = rt_stdin_read_byte();
    CHECK(b0 == 0);
    CHECK(spl_stdin_buffered_available() == 4095);
    for (size_t i = 1; i < sizeof(in_data); i++) {
        int64_t b = rt_stdin_read_byte();
        CHECK(b == (int64_t)(i & 0xFF));
    }
    CHECK(rt_stdin_read_byte() == -1);

    /* Restore stdio */
    CHECK(dup2(saved_out, STDOUT_FILENO) >= 0);
    CHECK(dup2(saved_in, STDIN_FILENO) >= 0);
    close(saved_out);
    close(saved_in);

    printf("terminal_selfcheck: PASS (buffered ANSI+writev %zu bytes in %lld us)\n",
           expected, (long long)term_us);
}

static void test_and_bench_rdma(void) {
    int64_t devs = spl_rdma_probe_devices();
    int64_t has_ibv = spl_rdma_has_verbs_library();
    int64_t has_cm = spl_rdma_has_rdmacm_library();
    CHECK(devs >= 0);

    /* Force software loopback pd (-1) so we deterministically verify ring loopback
     * even if no active HCA port is attached on this host. */
    int64_t pd = spl_rdma_alloc_pd(-1);
    CHECK(pd > 0);
    CHECK(spl_rdma_pd_is_hardware(pd) == 0);

    char src_buf[4096];
    char dst_buf[4096];
    memset(src_buf, 0x5A, sizeof(src_buf));
    memset(dst_buf, 0, sizeof(dst_buf));

    int64_t mr_src = spl_rdma_reg_mr(pd, (int64_t)(uintptr_t)src_buf, sizeof(src_buf), 1);
    int64_t mr_dst = spl_rdma_reg_mr(pd, (int64_t)(uintptr_t)dst_buf, sizeof(dst_buf), 1);
    CHECK(mr_src > 0 && mr_dst > 0);
    CHECK(spl_rdma_mr_lkey(mr_src) > 0 && spl_rdma_mr_rkey(mr_src) != 0);

    int64_t scq = spl_rdma_create_cq(pd, 128);
    int64_t rcq = spl_rdma_create_cq(pd, 128);
    CHECK(scq > 0 && rcq > 0);

    int64_t qp_a = spl_rdma_create_qp(pd, scq, rcq, 64);
    int64_t qp_b = spl_rdma_create_qp(pd, scq, rcq, 64);
    CHECK(qp_a > 0 && qp_b > 0);
    CHECK(spl_rdma_connect_loopback(qp_a, qp_b));

    CHECK(spl_rdma_post_recv(qp_b, 1001, mr_dst, 0, 4096) == 0);
    CHECK(spl_rdma_post_send(qp_a, 2001, mr_src, 0, 256) == 0);

    CHECK(spl_rdma_poll_cq(scq, 8) == 1);
    CHECK(spl_rdma_poll_wr_id(scq, 0) == 2001);
    CHECK(spl_rdma_poll_byte_len(scq, 0) == 256);
    CHECK(spl_rdma_poll_status(scq, 0) == 0);

    CHECK(spl_rdma_poll_cq(rcq, 8) == 1);
    CHECK(spl_rdma_poll_wr_id(rcq, 0) == 1001);
    CHECK(spl_rdma_poll_byte_len(rcq, 0) == 256);
    CHECK(spl_rdma_poll_status(rcq, 0) == 0);
    CHECK(memcmp(dst_buf, src_buf, 256) == 0);

    /* Loopback throughput benchmark */
    const int rdma_iters = 10000;
    int64_t r0 = now_us();
    for (int i = 0; i < rdma_iters; i++) {
        CHECK(spl_rdma_post_recv(qp_b, (int64_t)(i + 1), mr_dst, 0, 4096) == 0);
        CHECK(spl_rdma_post_send(qp_a, (int64_t)(i + 1), mr_src, 0, 4096) == 0);
        CHECK(spl_rdma_poll_cq(scq, 4) == 1);
        CHECK(spl_rdma_poll_cq(rcq, 4) == 1);
    }
    int64_t rdma_us = now_us() - r0;

    CHECK(spl_rdma_destroy_qp(qp_a));
    CHECK(spl_rdma_destroy_qp(qp_b));
    CHECK(spl_rdma_destroy_cq(scq));
    CHECK(spl_rdma_destroy_cq(rcq));
    CHECK(spl_rdma_dereg_mr(mr_src));
    CHECK(spl_rdma_dereg_mr(mr_dst));
    CHECK(spl_rdma_dealloc_pd(pd));

    printf("rdma_selfcheck: PASS (devs=%lld ibv=%lld rdmacm=%lld, %d 4K loopback ops in %lld us)\n",
           (long long)devs, (long long)has_ibv, (long long)has_cm,
           rdma_iters, (long long)rdma_us);
}

int main(void) {
    test_driver_slot_thread_safety();

    spl_driver* ud = spl_driver_create_uring(256);
    CHECK(ud != NULL);
    bench_driver_net_and_file("io_uring", ud);
    spl_driver_destroy(ud);

    spl_driver* ed = spl_driver_create_epoll(256);
    CHECK(ed != NULL);
    bench_driver_net_and_file("epoll", ed);
    spl_driver_destroy(ed);

    test_and_bench_terminal();
    test_and_bench_rdma();
    return 0;
}
