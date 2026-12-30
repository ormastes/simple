/* Running out of memory stops the process; it is never reported as success.
 *
 * Private to the hosted C runtime. Use these for every allocation whose failure
 * the Simple program could otherwise mistake for a result (a short array, an
 * empty text, a dropped element, a null object). `what` names the operation in
 * the message. A function whose contract is to report the failure (an error
 * code, an errno, a correct slower fallback) keeps the plain allocator and
 * checks it: the remaining plain calls ARE the exception list.
 */
#ifndef SIMPLE_RUNTIME_OOM_PRIVATE_H
#define SIMPLE_RUNTIME_OOM_PRIVATE_H

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#include <io.h>
#else
#include <unistd.h>
#if defined(__linux__)
#include <errno.h>
#include <sys/mman.h>
#endif
#if !(defined(_POSIX_C_SOURCE) && _POSIX_C_SOURCE >= 199506L) && \
    !(defined(_XOPEN_SOURCE) && _XOPEN_SOURCE >= 500) && \
    !defined(_GNU_SOURCE) && !defined(_DEFAULT_SOURCE) && \
    !defined(__APPLE__) && !defined(__FreeBSD__)
int ftrylockfile(FILE*);
#endif
#endif
#include "runtime_alloc_observer.h"

#if defined(_MSC_VER) && !defined(__clang__)
#define RT_OOM_COLD static __declspec(noinline)
#define RT_OOM_NORETURN __declspec(noreturn)
#define RT_OOM_UNLIKELY(c) (c)
#else
#define RT_OOM_COLD static __attribute__((noinline, cold, unused))
#define RT_OOM_NORETURN __attribute__((noreturn))
#define RT_OOM_UNLIKELY(c) __builtin_expect(!!(c), 0)
#endif

/* Same text and exit code as spl_panic, without needing it at link time:
 * several gates link runtime_native.c or runtime_memory.c alone.
 * Nothing here allocates or waits for a lock: write() instead of the stderr
 * stream, and _Exit() instead of exit(), which hangs while another thread is
 * blocked in a stdio read and is undefined when two threads stop at once.
 * So exit handlers do not run; buffered stdout is written when it is free. */
RT_OOM_NORETURN RT_OOM_COLD void rt_oom_stop(const char* message, int length) {
#if defined(_WIN32)
    (void)!_write(2, message, (unsigned)length);
    fflush(stdout);
#else
    (void)!write(2, message, (size_t)length);
    if (ftrylockfile(stdout) == 0) fflush(stdout);
#endif
    _Exit(1);
}

/* Tables and pixel buffers of this size are read all over the place. With 4 KiB
 * pages the page walks took a seventh of a rendered web frame. */
#define RT_HUGE_PAGE_BYTES ((size_t)2 << 20)
static inline void* rt_huge_pages(void* p, size_t bytes) {
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (p && bytes >= 2 * RT_HUGE_PAGE_BYTES) {
        uintptr_t from = ((uintptr_t)p + RT_HUGE_PAGE_BYTES - 1) & ~(uintptr_t)(RT_HUGE_PAGE_BYTES - 1);
        uintptr_t to = ((uintptr_t)p + bytes) & ~(uintptr_t)(RT_HUGE_PAGE_BYTES - 1);
        if (to > from) {
            int saved = errno;      /* advice only: a kernel without it says EINVAL */
            (void)madvise((void*)from, to - from, MADV_HUGEPAGE);
            errno = saved;
        }
    }
#else
    (void)bytes;
#endif
    return p;
}

RT_OOM_NORETURN RT_OOM_COLD void rt_oom_panic(const char* what, uint64_t bytes) {
    char message[160];
    rt_oom_stop(message, snprintf(message, sizeof(message), "panic: out of memory: %.60s: %llu bytes\n", what,
                                  (unsigned long long)bytes));
}

/* exit(1) for a panic, whose message is already out. exit() closes every stream
 * and waits for a thread that is blocked reading stdin; then stop without exit
 * handlers instead. The lock is kept, so no reader can start in between. */
static inline RT_OOM_NORETURN void rt_panic_exit(void) {
#if !defined(_WIN32)
    if (ftrylockfile(stdin) != 0) {
        if (ftrylockfile(stdout) == 0) fflush(stdout);
        _Exit(1);
    }
#endif
    exit(1);
}

/* A size that is negative or does not fit: no allocator can serve it. */
RT_OOM_NORETURN RT_OOM_COLD void rt_oom_panic_size(const char* what, int64_t count, uint64_t each) {
    char message[160];
    rt_oom_stop(message, snprintf(message, sizeof(message), "panic: out of memory: %.60s: %lld x %llu bytes\n", what,
                                  (long long)count, (unsigned long long)each));
}

static inline void* rt_oom_malloc(const char* what, size_t bytes) {
    void* p = rt_observed_malloc_v1(bytes ? bytes : 1);
    if (RT_OOM_UNLIKELY(!p)) rt_oom_panic(what, bytes);
    return p;
}

/* calloc itself refuses a count * size overflow. */
static inline void* rt_oom_calloc(const char* what, size_t count, size_t size) {
    void* p = rt_observed_calloc_v1(count ? count : 1, size ? size : 1);
    if (RT_OOM_UNLIKELY(!p)) rt_oom_panic_size(what, (int64_t)count, size);
    return p;
}

static inline void* rt_oom_realloc(const char* what, void* old, size_t bytes) {
    void* p = rt_observed_realloc_v1(old, bytes ? bytes : 1);
    if (RT_OOM_UNLIKELY(!p)) rt_oom_panic(what, bytes);
    return p;
}

static inline char* rt_oom_strdup(const char* what, const char* text) {
    size_t bytes = strlen(text) + 1;
    return (char*)memcpy(rt_oom_malloc(what, bytes), text, bytes);
}

#endif
