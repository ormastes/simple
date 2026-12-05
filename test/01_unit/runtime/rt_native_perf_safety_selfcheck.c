#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#include "runtime_native.c"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

typedef struct {
    int pipe_fds[2];
    int64_t token;
    int64_t got_n;
    int64_t got_fd;
    int64_t got_ready;
    int64_t got_token;
} PollThreadArg;

static void* poll_thread_fn(void* raw) {
    PollThreadArg* a = (PollThreadArg*)raw;
    int64_t lp = rt_event_loop_create();
    assert(lp != 0);
    assert(rt_event_loop_register(lp, a->pipe_fds[0], 0, a->token, 0) == 1);
    uint8_t byte = 0x5a;
    assert(write(a->pipe_fds[1], &byte, 1) == 1);
    a->got_n = rt_event_loop_poll(lp, 8, 1000);
    /* Sleep briefly to invite cross-thread clobbering if buffers were shared */
    usleep(5000);
    a->got_fd = rt_event_loop_poll_get_fd(0);
    a->got_ready = rt_event_loop_poll_get_ready(0);
    a->got_token = rt_event_loop_poll_get_token(0);
    assert(rt_event_loop_close(lp) == 1);
    return NULL;
}

static void* mt_registry_check(void* raw) {
    int64_t arr_val = (int64_t)(uintptr_t)raw;
    RtCoreArray* arr = rt_core_as_array(arr_val);
    assert(arr != NULL);
    assert(arr->len == 3);
    assert(rt_core_as_registered_array(arr_val) == arr);
    return NULL;
}

int main(void) {
    /* 1. Single-threaded immortal registry + rt_core_as_array / rt_core_as_string */
    SplArray* spl_arr = rt_array_new(4);
    assert(spl_arr != NULL);
    int64_t arr_val = (int64_t)(uintptr_t)spl_arr;
    rt_array_push(spl_arr, 10LL << 3);
    rt_array_push(spl_arr, 20LL << 3);
    rt_array_push(spl_arr, 30LL << 3);
    RtCoreArray* ca = rt_core_as_array(arr_val);
    assert(ca != NULL && ca->len == 3);
    assert(rt_core_as_registered_array(arr_val) == ca);
    assert(rt_core_as_registered_array(9LL) == NULL);

    const char* greeting = "hello-immortal";
    int64_t str_val = rt_string_new((const uint8_t*)greeting, strlen(greeting));
    RtCoreString* cs = rt_core_as_string(str_val);
    assert(cs != NULL && cs->len == (uint64_t)strlen(greeting));

    /* Bench single-threaded lookup latency before spawning any threads */
    volatile uintptr_t sink = 0;
    const int LOOKUP_ITERS = 2000000;
    double t0 = now_ns();
    for (int i = 0; i < LOOKUP_ITERS; i++) {
        RtCoreArray* p = rt_core_as_array(arr_val);
        sink += (uintptr_t)p;
    }
    double t1 = now_ns();
    double lookup_ns = (t1 - t0) / (double)LOOKUP_ITERS;

    /* 2. rt_file_mmap_read_bytes: empty (0 B), small (<4 KiB fread), large (>=4 KiB mmap), missing */
    const char* p_empty = "/tmp/rt_mmap_empty_selfcheck.bin";
    const char* p_small = "/tmp/rt_mmap_small_selfcheck.bin";
    const char* p_large = "/tmp/rt_mmap_large_selfcheck.bin";

    FILE* fe = fopen(p_empty, "wb");
    assert(fe && fclose(fe) == 0);
    int64_t b_empty = rt_file_mmap_read_bytes((const uint8_t*)p_empty, strlen(p_empty));
    RtCoreArray* ae = rt_core_as_array(b_empty);
    assert(ae != NULL && ae->len == 0);
    unlink(p_empty);

    uint8_t small_buf[128];
    for (int i = 0; i < 128; i++) small_buf[i] = (uint8_t)(i ^ 0x55);
    FILE* fs = fopen(p_small, "wb");
    assert(fs && fwrite(small_buf, 1, sizeof(small_buf), fs) == sizeof(small_buf) && fclose(fs) == 0);
    int64_t b_small = rt_file_mmap_read_bytes((const uint8_t*)p_small, strlen(p_small));
    RtCoreArray* as = rt_core_as_array(b_small);
    assert(as != NULL && as->len == 128);
    assert(memcmp(as->data, small_buf, sizeof(small_buf)) == 0);
    unlink(p_small);

    const size_t LARGE_SZ = 65536;
    uint8_t* large_buf = (uint8_t*)malloc(LARGE_SZ);
    assert(large_buf != NULL);
    for (size_t i = 0; i < LARGE_SZ; i++) large_buf[i] = (uint8_t)((i * 131 + 7) & 0xff);
    FILE* fl = fopen(p_large, "wb");
    assert(fl && fwrite(large_buf, 1, LARGE_SZ, fl) == LARGE_SZ && fclose(fl) == 0);

    double m0 = now_ns();
    int64_t b_large = rt_file_mmap_read_bytes((const uint8_t*)p_large, strlen(p_large));
    double m1 = now_ns();
    RtCoreArray* al = rt_core_as_array(b_large);
    assert(al != NULL && (size_t)al->len == LARGE_SZ);
    assert(memcmp(al->data, large_buf, LARGE_SZ) == 0);
    unlink(p_large);
    free(large_buf);

    assert(rt_file_mmap_read_bytes((const uint8_t*)p_large, strlen(p_large)) == rt_core_nil());

    /* 3. Multi-threaded check (__libc_single_threaded drops to 0) + thread-local event poll */
    pthread_t mt_t;
    assert(pthread_create(&mt_t, NULL, mt_registry_check, (void*)(uintptr_t)arr_val) == 0);
    assert(pthread_join(mt_t, NULL) == 0);

#if defined(__linux__)
    PollThreadArg pa, pb;
    assert(pipe(pa.pipe_fds) == 0);
    assert(pipe(pb.pipe_fds) == 0);
    pa.token = 111111LL;
    pb.token = 222222LL;
    pthread_t ta, tb;
    assert(pthread_create(&ta, NULL, poll_thread_fn, &pa) == 0);
    assert(pthread_create(&tb, NULL, poll_thread_fn, &pb) == 0);
    assert(pthread_join(ta, NULL) == 0);
    assert(pthread_join(tb, NULL) == 0);
    close(pa.pipe_fds[0]); close(pa.pipe_fds[1]);
    close(pb.pipe_fds[0]); close(pb.pipe_fds[1]);
    assert(pa.got_n == 1 && pa.got_fd == pa.pipe_fds[0] && pa.got_token == 111111LL);
    assert(pb.got_n == 1 && pb.got_fd == pb.pipe_fds[0] && pb.got_token == 222222LL);
#endif

    (void)sink;
    printf("PASS rt_native_perf_safety_selfcheck lookup_ns=%.2f mmap64k_us=%.2f\n",
           lookup_ns, (m1 - m0) / 1000.0);
    return 0;
}
