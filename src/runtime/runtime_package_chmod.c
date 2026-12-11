/* rt_package_chmod: sole C owner, shared by the ordinary (runtime.c) and
 * core-C runtime source lists. It used to live in runtime_core_host_services.c,
 * which only the core-C list carries (it collides with runtime.c), so an
 * ordinary-profile native-build (src/app/test_runner_new/main.spl) failed to
 * link with `undefined symbol: rt_package_chmod`.
 * Rust twin: src/compiler_rust/runtime/src/value/sffi/package.rs. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <stdint.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>

int32_t rt_package_chmod(const uint8_t* path, uint64_t path_len, int32_t mode) {
#if defined(_WIN32)
    (void)path;
    (void)path_len;
    (void)mode;
    return 0;
#else
    if (!path || path_len == 0 || path_len >= 4096) return -1;
    char buffer[4096];
    memcpy(buffer, path, (size_t)path_len);
    buffer[path_len] = '\0';
    return chmod(buffer, (mode_t)mode) == 0 ? 0 : -1;
#endif
}
