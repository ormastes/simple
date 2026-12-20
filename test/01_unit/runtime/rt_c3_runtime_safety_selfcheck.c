#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#ifdef NDEBUG
#error Assertions must remain enabled
#endif

#if defined(C3_RUNTIME_PREFETCH_MODE)
#include "runtime.c"
#include <assert.h>
#include <errno.h>
#include <stdio.h>
#include <sys/wait.h>

int main(void) {
    spl_prefetch_start("/etc/hosts");
    spl_prefetch_start("/etc/hosts");
    spl_prefetch_wait();
    errno = 0;
    assert(waitpid(-1, NULL, WNOHANG) == -1 && errno == ECHILD);
    assert(g_prefetch_pid == 0);
    printf("PASS rt_c3_runtime_safety_selfcheck prefetch\n");
    return 0;
}
#else
#include <stdio.h>
static int g_force_short_fread = 0;
static size_t probe_fread(void *ptr, size_t size, size_t nmemb, FILE *stream) {
    size_t got = fread(ptr, size, nmemb, stream);
    if (g_force_short_fread && size == 1 && nmemb > 1 && got > 1) {
        return 1;
    }
    return got;
}
#define fread probe_fread
#include "runtime_native.c"
#undef fread

#include <assert.h>
#include <pthread.h>
#include <string.h>
#include <unistd.h>

static const uint8_t k_lit[] = "c3_concurrent_literal_probe_long";
static int64_t g_vals[8];
static pthread_barrier_t g_bar;

static void* literal_worker(void* arg) {
    int idx = *(int*)arg;
    pthread_barrier_wait(&g_bar);
    g_vals[idx] = rt_string_new_literal(k_lit, sizeof(k_lit) - 1);
    return NULL;
}

static void test_literal_intern_race(void) {
    uint64_t before_count = rt_literal_intern_count;
    pthread_t th[8];
    int ids[8];
    pthread_barrier_init(&g_bar, NULL, 8);
    for (int i = 0; i < 8; i++) {
        ids[i] = i;
        assert(pthread_create(&th[i], NULL, literal_worker, &ids[i]) == 0);
    }
    for (int i = 0; i < 8; i++) pthread_join(th[i], NULL);
    pthread_barrier_destroy(&g_bar);
    for (int i = 1; i < 8; i++) {
        assert(g_vals[i] == g_vals[0]);
    }
    assert(rt_literal_intern_count == before_count + 1);
}

static void test_mmap_short_read_cleanup(void) {
    char tmpl[] = "/tmp/c3_short_read_XXXXXX";
    int fd = mkstemp(tmpl);
    assert(fd >= 0);
    uint8_t payload[64];
    memset(payload, 0x42, sizeof(payload));
    assert(write(fd, payload, sizeof(payload)) == (ssize_t)sizeof(payload));
    close(fd);

    g_force_short_fread = 1;
    int64_t short_res = rt_file_mmap_read_bytes((const uint8_t*)tmpl, (uint64_t)strlen(tmpl));
    g_force_short_fread = 0;
    assert(short_res == rt_core_nil());

    int64_t ok_res = rt_file_mmap_read_bytes((const uint8_t*)tmpl, (uint64_t)strlen(tmpl));
    assert(ok_res != rt_core_nil());
    SplArray* ok_arr = (SplArray*)(uintptr_t)ok_res;
    RtCoreArray* core = rt_core_array_ptr(ok_arr);
    assert(core != NULL && core->len == sizeof(payload));
    rt_array_free(ok_arr);
    unlink(tmpl);
}

int main(void) {
    test_literal_intern_race();
    test_mmap_short_read_cleanup();
    printf("PASS rt_c3_runtime_safety_selfcheck native\n");
    return 0;
}
#endif
