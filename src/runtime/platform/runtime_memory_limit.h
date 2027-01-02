/* runtime_memory_limit.h — process RSS enforcement for SIMPLE_MEMORY_LIMIT_MB.
 *
 * Parity with the Rust seed's watchdog/memory_guard
 * (src/compiler_rust/compiler/src/watchdog.rs: memory_limit_bytes,
 * start_memory_guard) for all self-hosted native binaries linked against
 * runtime_native.c (simple, simple_build_runner, simple_test_runner,
 * simple_mcp_server, simple_lsp_mcp_server, and user native binaries).
 *
 * Tracks bug: simple_memory_limit_mb_only_logged_by_self_hosted_2026-12-24
 *
 * Semantics:
 *   - Reads SIMPLE_MEMORY_LIMIT_MB (falling back to legacy
 *     SIMPLE_TEST_MEMORY_LIMIT_MB when unset or empty).
 *   - Unset, empty, or "0" disables enforcement with zero overhead: no /proc
 *     read and no background thread.
 *   - Positive integer N (MiB) enforces RSS <= N * 1024 * 1024 bytes:
 *       1. Synchronously at __simple_runtime_init() startup.
 *       2. Periodically (~every 1 MiB of rt_alloc traffic) so short-lived
 *          burst allocations are caught before process exit.
 *       3. Continuously on a detached background watchdog thread (50 ms poll)
 *          so non-rt_alloc (malloc / mmap / LLVM / idle) RSS growth is caught.
 *   - On exceedance, prints:
 *       error: simple-runtime aborted: RSS <rss_mb>MB exceeds SIMPLE_MEMORY_LIMIT_MB=<limit_mb>MB
 *     to stderr and terminates with exit code 137 (matching watchdog.rs).
 *
 * All helpers have internal (`static`) linkage so including this header in
 * runtime_native.c adds zero new exported symbols to the Stage 4 core runtime
 * archive contract.
 */
#ifndef SPL_RUNTIME_MEMORY_LIMIT_H
#define SPL_RUNTIME_MEMORY_LIMIT_H

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) || defined(__clang__)
#define SPL_MEM_LIMIT_MAYBE_UNUSED __attribute__((unused))
#define SPL_MEM_LIMIT_UNLIKELY(x)  __builtin_expect(!!(x), 0)
#else
#define SPL_MEM_LIMIT_MAYBE_UNUSED
#define SPL_MEM_LIMIT_UNLIKELY(x)  (x)
#endif

#if defined(_WIN32)
#include <windows.h>
#include <psapi.h>
#elif !defined(__simpleos__)
#include <fcntl.h>
#include <pthread.h>
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <TargetConditionals.h>
#if TARGET_OS_IPHONE /* <libproc.h> is private there: use the mach call */
#include <mach/mach_init.h>
#include <mach/task.h>
#include <mach/task_info.h>
#else
#include <libproc.h>
#include <sys/resource.h>
#endif
#elif defined(__FreeBSD__)
#include <sys/sysctl.h>
#include <sys/user.h>
#endif
#endif

#ifndef SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1
#define SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1 pthread_create
#endif

static uint64_t spl_mem_limit_bytes = 0;
static uint64_t spl_mem_limit_mb = 0;
static uint64_t spl_mem_limit_alloc_accum = 0;
#if defined(_WIN32)
static volatile LONG spl_mem_limit_started = 0;
static volatile LONG spl_mem_limit_stop = 0;
static volatile LONG spl_mem_limit_aborting = 0;
#else
static int spl_mem_limit_started = 0;
static int spl_mem_limit_stop = 0;
static int spl_mem_limit_aborting = 0;
#endif

#define SPL_MEM_LIMIT_POLL_MS          50
#define SPL_MEM_LIMIT_ALLOC_STRIDE     (1024ULL * 1024ULL)
#define SPL_MEM_LIMIT_MAX_MB           (UINT64_MAX / (1024ULL * 1024ULL))

/* Parse a strict unsigned decimal MiB value.
 * Returns:  1 = valid positive limit written to *out_mb,
 *           0 = unset / empty / "0" (disabled),
 *          -1 = malformed non-empty value. */
static SPL_MEM_LIMIT_MAYBE_UNUSED int spl_mem_limit_parse_mb_str(const char* raw, uint64_t* out_mb) {
    if (!raw) return 0;
    while (*raw == ' ' || *raw == '\t' || *raw == '\r' || *raw == '\n') raw++;
    if (*raw == '\0') return 0;
    uint64_t value = 0;
    int digits = 0;
    while (*raw >= '0' && *raw <= '9') {
        uint64_t digit = (uint64_t)(*raw - '0');
        if (value > (SPL_MEM_LIMIT_MAX_MB - digit) / 10ULL) return -1;
        value = value * 10ULL + digit;
        digits = 1;
        raw++;
    }
    while (*raw == ' ' || *raw == '\t' || *raw == '\r' || *raw == '\n') raw++;
    if (!digits || *raw != '\0') return -1;
    if (value == 0) return 0;
    *out_mb = value;
    return 1;
}

static SPL_MEM_LIMIT_MAYBE_UNUSED int spl_mem_limit_read_env_copy(const char* key, char* buf, size_t cap) {
    if (!buf || cap == 0) return 0;
    buf[0] = '\0';
#if defined(_MSC_VER) || (defined(_WIN32) && defined(_UCRT))
    char* v = NULL;
    size_t n = 0;
    if (_dupenv_s(&v, &n, key) != 0 || !v) return 0;
    size_t len = strlen(v);
    if (len >= cap) len = cap - 1;
    memcpy(buf, v, len);
    buf[len] = '\0';
    free(v);
    return buf[0] != '\0';
#else
    const char* v = getenv(key);
    if (!v || v[0] == '\0') return 0;
    size_t len = strlen(v);
    if (len >= cap) len = cap - 1;
    memcpy(buf, v, len);
    buf[len] = '\0';
    return 1;
#endif
}

static SPL_MEM_LIMIT_MAYBE_UNUSED uint64_t spl_mem_limit_read_rss_bytes(void) {
#if defined(_WIN32)
    PROCESS_MEMORY_COUNTERS_EX pmc;
    memset(&pmc, 0, sizeof(pmc));
    pmc.cb = (DWORD)sizeof(pmc);
    if (!K32GetProcessMemoryInfo(GetCurrentProcess(), (PROCESS_MEMORY_COUNTERS*)&pmc, pmc.cb)) {
        return 0;
    }
    return (uint64_t)pmc.WorkingSetSize;
#elif defined(__APPLE__) && TARGET_OS_IPHONE
    mach_task_basic_info_data_t info;
    mach_msg_type_number_t count = MACH_TASK_BASIC_INFO_COUNT;
    if (task_info(mach_task_self(), MACH_TASK_BASIC_INFO, (task_info_t)&info, &count) != KERN_SUCCESS) return 0;
    return (uint64_t)info.resident_size;
#elif defined(__APPLE__)
    pid_t self_pid = getpid();
    uint64_t mem_bytes = 0;
    struct proc_taskinfo ti;
    memset(&ti, 0, sizeof(ti));
    if (proc_pidinfo(self_pid, PROC_PIDTASKINFO, 0, &ti, (int)sizeof(ti)) == (int)sizeof(ti)) {
        mem_bytes = (uint64_t)ti.pti_resident_size;
    }
    struct rusage_info_v2 ri;
    memset(&ri, 0, sizeof(ri));
    if (proc_pid_rusage(self_pid, RUSAGE_INFO_V2, (rusage_info_t *)&ri) == 0) {
        if ((uint64_t)ri.ri_phys_footprint > mem_bytes) {
            mem_bytes = (uint64_t)ri.ri_phys_footprint;
        }
    }
    return mem_bytes;
#elif defined(__FreeBSD__)
    struct kinfo_proc kp;
    size_t len = sizeof(kp);
    int mib[4] = { CTL_KERN, KERN_PROC, KERN_PROC_PID, (int)getpid() };
    if (sysctl(mib, 4, &kp, &len, NULL, 0) != 0 || len != sizeof(kp)) return 0;
    long page_size = sysconf(_SC_PAGESIZE);
    if (page_size <= 0 || kp.ki_rssize <= 0) return 0;
    return (uint64_t)kp.ki_rssize * (uint64_t)page_size;
#elif defined(__linux__)
    int fd = open("/proc/self/statm", O_RDONLY);
    if (fd < 0) return 0;
    char buf[128];
    ssize_t n = read(fd, buf, sizeof(buf) - 1);
    close(fd);
    if (n <= 0) return 0;
    buf[n] = '\0';
    /* /proc/self/statm: "<size> <resident> <shared> ..." (in pages). */
    const char* p = buf;
    while (*p == ' ' || *p == '\t') p++;
    while (*p >= '0' && *p <= '9') p++;
    while (*p == ' ' || *p == '\t') p++;
    if (*p < '0' || *p > '9') return 0;
    uint64_t pages = 0;
    while (*p >= '0' && *p <= '9') {
        pages = pages * 10ULL + (uint64_t)(*p - '0');
        p++;
    }
    long page_size = sysconf(_SC_PAGESIZE);
    if (page_size <= 0) page_size = 4096;
    return pages * (uint64_t)page_size;
#else
    return 0;
#endif
}

static SPL_MEM_LIMIT_MAYBE_UNUSED size_t spl_mem_limit_append_str(char* buf, size_t pos, size_t cap, const char* s) {
    while (*s && pos + 1 < cap) buf[pos++] = *s++;
    return pos;
}

static SPL_MEM_LIMIT_MAYBE_UNUSED size_t spl_mem_limit_append_u64(char* buf, size_t pos, size_t cap, uint64_t v) {
    char tmp[24];
    size_t n = 0;
    do {
        tmp[n++] = (char)('0' + (v % 10ULL));
        v /= 10ULL;
    } while (v != 0 && n < sizeof(tmp));
    while (n > 0 && pos + 1 < cap) buf[pos++] = tmp[--n];
    return pos;
}

static SPL_MEM_LIMIT_MAYBE_UNUSED void spl_mem_limit_abort_now(uint64_t rss_bytes, uint64_t limit_mb) {
#if defined(_WIN32)
    if (InterlockedExchange(&spl_mem_limit_aborting, 1) != 0) {
        Sleep(1000);
        ExitProcess(137);
    }
#else
    if (__atomic_exchange_n(&spl_mem_limit_aborting, 1, __ATOMIC_SEQ_CST) != 0) {
        _exit(137);
    }
#endif
    char msg[192];
    size_t pos = 0;
    pos = spl_mem_limit_append_str(msg, pos, sizeof(msg), "error: simple-runtime aborted: RSS ");
    pos = spl_mem_limit_append_u64(msg, pos, sizeof(msg), rss_bytes / (1024ULL * 1024ULL));
    pos = spl_mem_limit_append_str(msg, pos, sizeof(msg), "MB exceeds SIMPLE_MEMORY_LIMIT_MB=");
    pos = spl_mem_limit_append_u64(msg, pos, sizeof(msg), limit_mb);
    pos = spl_mem_limit_append_str(msg, pos, sizeof(msg), "MB\n");
    msg[pos] = '\0';
#if defined(_WIN32)
    fputs(msg, stderr);
    fflush(stderr);
    ExitProcess(137);
#elif !defined(__simpleos__)
    ssize_t unused = write(2, msg, pos);
    (void)unused;
    _exit(137);
#else
    fputs(msg, stderr);
    fflush(stderr);
    _Exit(137);
#endif
}

static SPL_MEM_LIMIT_MAYBE_UNUSED void spl_mem_limit_check_now(void) {
    uint64_t limit = spl_mem_limit_bytes;
    if (SPL_MEM_LIMIT_UNLIKELY(limit > 0)) {
        uint64_t rss = spl_mem_limit_read_rss_bytes();
        if (rss > limit) {
            spl_mem_limit_abort_now(rss, spl_mem_limit_mb);
        }
    }
}

static SPL_MEM_LIMIT_MAYBE_UNUSED void spl_mem_limit_on_alloc(size_t size) {
    uint64_t limit = spl_mem_limit_bytes;
    if (!SPL_MEM_LIMIT_UNLIKELY(limit > 0)) return;
    if (size >= SPL_MEM_LIMIT_ALLOC_STRIDE) {
        spl_mem_limit_check_now();
        return;
    }
#if defined(_WIN32)
    uint64_t prev = (uint64_t)InterlockedExchangeAdd64((volatile LONG64*)&spl_mem_limit_alloc_accum, (LONG64)size);
    if (prev + (uint64_t)size >= SPL_MEM_LIMIT_ALLOC_STRIDE) {
        InterlockedExchange64((volatile LONG64*)&spl_mem_limit_alloc_accum, 0);
        spl_mem_limit_check_now();
    }
#else
    uint64_t total = __atomic_add_fetch(&spl_mem_limit_alloc_accum, (uint64_t)size, __ATOMIC_RELAXED);
    if (total >= SPL_MEM_LIMIT_ALLOC_STRIDE) {
        __atomic_store_n(&spl_mem_limit_alloc_accum, 0, __ATOMIC_RELAXED);
        spl_mem_limit_check_now();
    }
#endif
}

#if defined(_WIN32)
static DWORD WINAPI spl_mem_limit_thread_win(LPVOID arg) {
    (void)arg;
    while (InterlockedCompareExchange(&spl_mem_limit_stop, 0, 0) == 0) {
        spl_mem_limit_check_now();
        Sleep(SPL_MEM_LIMIT_POLL_MS);
    }
    return 0;
}
#elif !defined(__simpleos__)
static void* spl_mem_limit_thread_posix(void* arg) {
    (void)arg;
    struct timespec req;
    req.tv_sec = 0;
    req.tv_nsec = (long)SPL_MEM_LIMIT_POLL_MS * 1000000L;
    while (__atomic_load_n(&spl_mem_limit_stop, __ATOMIC_ACQUIRE) == 0) {
        spl_mem_limit_check_now();
        nanosleep(&req, NULL);
    }
    return NULL;
}
#endif

static SPL_MEM_LIMIT_MAYBE_UNUSED void spl_mem_limit_init(void) {
#if defined(_WIN32)
    if (InterlockedCompareExchange(&spl_mem_limit_started, 1, 0) != 0) return;
#else
    int expected = 0;
    if (!__atomic_compare_exchange_n(&spl_mem_limit_started, &expected, 1, 0,
                                     __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
        return;
    }
#endif
    char raw[64];
    const char* source_key = "SIMPLE_MEMORY_LIMIT_MB";
    if (!spl_mem_limit_read_env_copy("SIMPLE_MEMORY_LIMIT_MB", raw, sizeof(raw))) {
        source_key = "SIMPLE_TEST_MEMORY_LIMIT_MB";
        if (!spl_mem_limit_read_env_copy("SIMPLE_TEST_MEMORY_LIMIT_MB", raw, sizeof(raw))) {
            return;
        }
    }
    uint64_t limit_mb = 0;
    int parsed = spl_mem_limit_parse_mb_str(raw, &limit_mb);
    if (parsed < 0) {
        fprintf(stderr, "[simple-runtime] warning: ignoring invalid %s=%s\n", source_key, raw);
        fflush(stderr);
        return;
    }
    if (parsed == 0) return;

    uint64_t initial_rss = spl_mem_limit_read_rss_bytes();
    if (initial_rss == 0) {
        fprintf(stderr, "[watchdog] warning: SIMPLE_MEMORY_LIMIT_MB set but RSS is unreadable on this platform; limit not enforced\n");
        fflush(stderr);
        return;
    }

    spl_mem_limit_mb = limit_mb;
    spl_mem_limit_bytes = limit_mb * 1024ULL * 1024ULL;
    if (initial_rss > spl_mem_limit_bytes) {
        spl_mem_limit_abort_now(initial_rss, limit_mb);
    }

#if defined(_WIN32)
    HANDLE th = CreateThread(NULL, 64 * 1024, spl_mem_limit_thread_win, NULL, 0, NULL);
    if (th != NULL) CloseHandle(th);
#elif !defined(__simpleos__)
    pthread_t th;
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) == 0) {
        pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
        (void)SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1(&th, &attr, spl_mem_limit_thread_posix, NULL);
        pthread_attr_destroy(&attr);
    }
#endif
}

static SPL_MEM_LIMIT_MAYBE_UNUSED void spl_mem_limit_shutdown(void) {
#if defined(_WIN32)
    InterlockedExchange(&spl_mem_limit_stop, 1);
#else
    __atomic_store_n(&spl_mem_limit_stop, 1, __ATOMIC_RELEASE);
#endif
}

#endif /* SPL_RUNTIME_MEMORY_LIMIT_H */
