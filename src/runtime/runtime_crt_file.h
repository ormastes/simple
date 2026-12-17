#ifndef SIMPLE_RUNTIME_CRT_FILE_H
#define SIMPLE_RUNTIME_CRT_FILE_H
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#include <errno.h>
#include <stdarg.h>
#include <fcntl.h>
#include <io.h>
#include <direct.h>
#include <sys/stat.h>
#include "platform/runtime_win_long_path.h"

static inline wchar_t* rt_crt_widen_or_einval(const char* path) {
    if (!path) {
        errno = EINVAL;
        return NULL;
    }
    int prev_errno = errno;
    errno = 0;
    wchar_t* wide = rt_win_long_path_widen(path);
    if (!wide) {
        errno = (errno == ENOMEM) ? ENOMEM : EINVAL;
        return NULL;
    }
    errno = prev_errno;
    return wide;
}

static inline int rt_crt_mode_to_wide(const char* mode, wchar_t* out, size_t cap) {
    if (!mode || cap == 0) {
        errno = EINVAL;
        return 0;
    }
    size_t i = 0;
    while (mode[i] != '\0') {
        unsigned char ch = (unsigned char)mode[i];
        if (i + 1 >= cap || ch >= 0x80u) {
            errno = EINVAL;
            return 0;
        }
        out[i] = (wchar_t)ch;
        i++;
    }
    if (i == 0) {
        errno = EINVAL;
        return 0;
    }
    out[i] = L'\0';
    return 1;
}

static inline int rt_crt_rmdir(const char* path) {
    wchar_t* wide = rt_crt_widen_or_einval(path);
    if (!wide) return -1;
    int rc = _wrmdir(wide);
    int saved_errno = errno;
    free(wide);
    errno = saved_errno;
    return rc;
}

static inline int rt_crt_unlink(const char* path) {
    wchar_t* wide = rt_crt_widen_or_einval(path);
    if (!wide) return -1;
    int rc = _wunlink(wide);
    int saved_errno = errno;
    free(wide);
    errno = saved_errno;
    return rc;
}
#endif
#if defined(_MSC_VER) || (defined(_WIN32) && defined(_UCRT))
#include <share.h>
static inline int rt_crt_open(const char* path, int flags, ...) {
    int mode = 0;
    if (flags & _O_CREAT) {
        va_list args;
        va_start(args, flags);
        mode = va_arg(args, int);
        va_end(args);
        /* Legacy _open ignores POSIX group/other permission bits. Secure
         * _sopen_s rejects them instead; retain the legacy owner bits. */
        mode &= _S_IREAD | _S_IWRITE;
    }
    wchar_t* wide = rt_crt_widen_or_einval(path);
    if (!wide) return -1;
    int fd = -1;
    int err = _wsopen_s(&fd, wide, flags, _SH_DENYNO, mode);
    int saved_errno = (err == 0) ? errno : err;
    free(wide);
    errno = saved_errno;
    return err == 0 ? fd : -1;
}
static inline FILE* rt_crt_fopen(const char* path, const char* mode) {
    wchar_t wmode[32];
    if (!rt_crt_mode_to_wide(mode, wmode, sizeof(wmode) / sizeof(wmode[0]))) return NULL;
    wchar_t* wide = rt_crt_widen_or_einval(path);
    if (!wide) return NULL;
    FILE* file = _wfsopen(wide, wmode, _SH_DENYNO);
    int saved_errno = errno;
    free(wide);
    errno = saved_errno;
    return file;
}
static inline int rt_crt_wopen(const wchar_t* path, int flags, int mode) {
    int fd = -1;
    mode &= _S_IREAD | _S_IWRITE;
    return _wsopen_s(&fd, path, flags, _SH_DENYNO, mode) == 0 ? fd : -1;
}
static inline FILE* rt_crt_wfopen(const wchar_t* path, const wchar_t* mode) {
    return _wfsopen(path, mode, _SH_DENYNO);
}
#define rt_crt_read _read
#define rt_crt_write _write
#define rt_crt_close _close
#elif defined(_WIN32)
static inline int rt_crt_open(const char* path, int flags, ...) {
    int mode = 0;
    if (flags & _O_CREAT) {
        va_list args;
        va_start(args, flags);
        mode = va_arg(args, int);
        va_end(args);
        mode &= _S_IREAD | _S_IWRITE;
    }
    wchar_t* wide = rt_crt_widen_or_einval(path);
    if (!wide) return -1;
    int fd = _wopen(wide, flags, mode);
    int saved_errno = errno;
    free(wide);
    errno = saved_errno;
    return fd;
}
static inline FILE* rt_crt_fopen(const char* path, const char* mode) {
    wchar_t wmode[32];
    if (!rt_crt_mode_to_wide(mode, wmode, sizeof(wmode) / sizeof(wmode[0]))) return NULL;
    wchar_t* wide = rt_crt_widen_or_einval(path);
    if (!wide) return NULL;
    FILE* file = _wfopen(wide, wmode);
    int saved_errno = errno;
    free(wide);
    errno = saved_errno;
    return file;
}
#define rt_crt_wopen _wopen
#define rt_crt_wfopen _wfopen
#define rt_crt_read _read
#define rt_crt_write _write
#define rt_crt_close _close
#else
#define rt_crt_open open
#define rt_crt_wopen _wopen
#define rt_crt_fopen fopen
#define rt_crt_wfopen _wfopen
#define rt_crt_rmdir rmdir
#define rt_crt_unlink unlink
#define rt_crt_read read
#define rt_crt_write write
#define rt_crt_close close
#endif
#endif
