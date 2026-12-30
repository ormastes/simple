/*
 * The operating system's secure random source, for every rt_random_* and
 * rt_entropy_* function.
 *
 * It asks the system call first: that needs no file descriptor, so a client
 * that uses up the descriptors of a server cannot make this fail. /dev/urandom
 * is the fallback where the call does not exist.
 */
#ifndef SPL_RUNTIME_OS_RANDOM_PRIVATE_H
#define SPL_RUNTIME_OS_RANDOM_PRIVATE_H

#include <errno.h>
#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#  include <string.h>
#else
#  include <fcntl.h>
#  include <unistd.h>
#  if defined(__linux__)
#    include <sys/syscall.h>
extern long syscall(long number, ...);
#  elif defined(__APPLE__)
#    include <TargetConditionals.h>
#    include <stdlib.h>
#    include <sys/types.h>
#    if !TARGET_OS_IPHONE /* the iOS SDK has no <sys/random.h> */
#      include <sys/random.h>
#    endif
#  elif defined(__FreeBSD__)
#    include <sys/types.h>
#    include <sys/random.h>
#  endif
#endif

/* Up to 256 bytes from the system call: the count, or -1 with errno. */
#if !defined(_WIN32)
static ssize_t rt_os_random_call(void* out, size_t len) {
#if defined(__linux__) && defined(SYS_getrandom)
    return (ssize_t)syscall(SYS_getrandom, out, len, 0);
#elif defined(__FreeBSD__)
    return getrandom(out, len, 0);
#elif defined(__APPLE__) && TARGET_OS_IPHONE
    arc4random_buf(out, len);
    return (ssize_t)len;
#elif defined(__APPLE__)
    return getentropy(out, len) == 0 ? (ssize_t)len : -1;
#else
    (void)out;
    (void)len;
    errno = ENOSYS;
    return -1;
#endif
}
#endif

/* 1 when all of out is random, else 0; then out must not be used. */
static int rt_os_random_fill(void* out, size_t len) {
    uint8_t* bytes = (uint8_t*)out;
    size_t offset = 0;
#if defined(_WIN32)
    typedef long (WINAPI *Fill)(void*, unsigned char*, unsigned long, unsigned long);
    static const wchar_t leaf[] = L"\\bcrypt.dll";
    wchar_t path[MAX_PATH];
    UINT dir_len = GetSystemDirectoryW(path, MAX_PATH);
    HMODULE library = NULL;
    Fill fill = NULL;
    int ok;
    if (dir_len == 0 || dir_len > MAX_PATH - sizeof(leaf) / sizeof(leaf[0])) return 0;
    memcpy(path + dir_len, leaf, sizeof(leaf));
    library = LoadLibraryW(path);
    if (library) fill = (Fill)(void*)GetProcAddress(library, "BCryptGenRandom");
    ok = fill != NULL;
    while (ok && offset < len) {
        unsigned long chunk = (unsigned long)(len - offset > 1048576u ? 1048576u : len - offset);
        ok = fill(NULL, bytes + offset, chunk, 0x00000002 /* BCRYPT_USE_SYSTEM_PREFERRED_RNG */) == 0;
        offset += chunk;
    }
    if (library) FreeLibrary(library);
    return ok;
#else
    int fd;
    while (offset < len) {
        ssize_t n = rt_os_random_call(bytes + offset, len - offset > 256u ? 256u : len - offset);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        offset += (size_t)n;
    }
    if (offset == len) return 1;
#ifdef O_CLOEXEC
    fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
#else
    fd = open("/dev/urandom", O_RDONLY);
#endif
    if (fd < 0) return 0;
    while (offset < len) {
        ssize_t n = read(fd, bytes + offset, len - offset);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        offset += (size_t)n;
    }
    close(fd);
    return offset == len;
#endif
}

#endif /* SPL_RUNTIME_OS_RANDOM_PRIVATE_H */
