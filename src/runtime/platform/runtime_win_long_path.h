/*
 * Shared Windows long-path helper.
 *
 * Widen a UTF-8 path to UTF-16 and, when it is long enough to hit the
 * MAX_PATH (260) ceiling, resolve it to an absolute path and add the
 * `\\?\` extended-length prefix. A WIDE Win32 call (CreateFileW, etc.) is
 * NOT by itself exempt from MAX_PATH -- it still caps unless the path
 * carries the prefix, which is why a 266-character diagnostic file could be
 * written but not read back (2026-09-25).
 *
 * This used to be a byte-identical `static` copy pasted independently into
 * runtime.c, runtime_legacy_core.c and runtime_native.c. That was fragile by
 * construction: whichever TU's copy an archive linked first was a coin flip,
 * and two of the three copies were fixed for the MAX_PATH bug on different
 * days before someone noticed the third was still stale. Pulling it into one
 * header used by all Windows open/create/stat/rename/remove call sites means
 * there is exactly one place left to fix.
 *
 * `static inline` (not extern) so every translation unit that includes this
 * header still gets its own local definition -- no new cross-TU symbol, no
 * new baseline row needed for the push-rt-dual-implementation ratchet, and
 * no ODR risk from differing TU-local `static` copies (there is only one
 * copy of the *text* now, so they cannot diverge again).
 *
 * UNC (`\\...`) and already-prefixed paths are left untouched; a short
 * drive-absolute path is left untouched too since it cannot be long enough
 * to matter. Anything else is resolved via GetFullPathNameW and prefixed
 * only once the resolved length is >= 248 wide chars (a small safety margin
 * under 260). Caller frees the returned buffer with `free`.
 */
#ifndef SIMPLE_RUNTIME_WIN_LONG_PATH_H
#define SIMPLE_RUNTIME_WIN_LONG_PATH_H

#if defined(_WIN32)

#include <errno.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <wchar.h>
#include <windows.h>

/* Match the Git Bash /tmp mount before CRT or Win32 file operations.
 * Input is length-delimited. Return 0 for a different mount, 1 for a
 * complete rewrite, -1 on conversion or capacity failure. */
static inline int rt_win_map_tmp(const char* path, size_t len, char* out, size_t cap) {
    if (len < 4 || memcmp(path, "/tmp", 4) || (len > 4 && path[4] != '/')) return 0;
    /* Narrow getenv uses the CRT code page, while the file adapters expect
     * UTF-8. Read the Windows environment directly, including long paths. */
    wchar_t local[260];
    wchar_t* temp = local;
    DWORD n = GetEnvironmentVariableW(L"TEMP", local, 260);
    if (!n) return 0;
    if (n >= 260) {
        DWORD size = n; /* Required wide characters, including the terminator. */
        temp = (wchar_t*)malloc((size_t)size * sizeof(wchar_t));
        if (!temp) return -1;
        n = GetEnvironmentVariableW(L"TEMP", temp, size);
        if (!n || n >= size) {
            free(temp);
            return -1;
        }
    }
    DWORD end = n;
    while (end && (temp[end - 1] == L'/' || temp[end - 1] == L'\\')) --end;
    if (!end) {
        if (temp != local) free(temp);
        return 0;
    }
    /* C: alone denotes the drive's current directory, not its root. */
    if (len == 4 && end == 2 && temp[1] == L':' && n > end) temp[end++] = L'\\';
    temp[end] = 0;
    size_t tail = len - 4;
    int bytes = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, temp, -1, NULL, 0, NULL, NULL);
    int ok = bytes > 0 && (size_t)bytes <= cap && tail <= cap - (size_t)bytes &&
        WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, temp, -1, out, bytes, NULL, NULL) == bytes;
    if (temp != local) free(temp);
    if (!ok) return -1;
    size_t base = (size_t)bytes - 1;
    memcpy(out + base, path + 4, tail);
    out[base + tail] = '\0';
    return 1;
}

/* Exclusive-create and copy/link callers validate nonempty, NUL-free
 * input before requesting a private, NUL-terminated path. */
static inline char* rt_win_dup_file_path(const char* path, size_t len) {
    char mapped[4096];
    int status = rt_win_map_tmp(path, len, mapped, sizeof(mapped));
    if (status < 0) return NULL;
    if (status > 0) {
        path = mapped;
        len = strlen(mapped);
    }
    char* owned = (char*)malloc(len + 1);
    if (!owned) return NULL;
    memcpy(owned, path, len);
    owned[len] = '\0';
    return owned;
}

static inline wchar_t* rt_win_long_path_widen(const char* path) {
    static const wchar_t sep = (wchar_t)92;
    int wide_len = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, -1, NULL, 0);
    if (wide_len <= 0) return NULL;
    wchar_t* wide = (wchar_t*)malloc((size_t)wide_len * sizeof(wchar_t));
    if (!wide) return NULL;
    if (!MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, -1, wide, wide_len)) {
        free(wide);
        return NULL;
    }
    /* A short relative spelling can still resolve beyond MAX_PATH. Only skip
     * resolution for a short drive-absolute path; UNC/extended paths retain
     * their existing spelling. */
    if (wide[0] == sep && wide[1] == sep) return wide;
    if (wide_len - 1 < 248 && wide_len > 3 && wide[1] == L':' &&
        (wide[2] == sep || wide[2] == L'/')) return wide;
    {
        wchar_t* scan;
        DWORD need;
        wchar_t* full;
        wchar_t* out;
        for (scan = wide; *scan; scan++) { if (*scan == L'/') *scan = sep; }
        need = GetFullPathNameW(wide, 0, NULL, NULL);
        if (need == 0) return wide;
        full = (wchar_t*)malloc(((size_t)need + 8) * sizeof(wchar_t));
        if (!full) return wide;
        {
            DWORD written = GetFullPathNameW(wide, need, full, NULL);
            if (written == 0 || written >= need) { free(full); return wide; }
        }
        if (wcslen(full) < 248) { free(full); return wide; }
        out = (wchar_t*)malloc(((size_t)wcslen(full) + 8) * sizeof(wchar_t));
        if (!out) { free(full); return wide; }
        out[0] = sep; out[1] = sep; out[2] = L'?'; out[3] = sep;
        memcpy(out + 4, full, (wcslen(full) + 1) * sizeof(wchar_t));
        free(full);
        free(wide);
        return out;
    }
}

/* A private diagnostic sink may only be created under real drive-absolute
 * directories. This rejects existing junction/symlink ancestors; CREATE_NEW
 * and OPEN_REPARSE_POINT reject an existing leaf in the caller. */
static inline int rt_win_profile_path_parents_are_real(wchar_t* path) {
    size_t start = 0;
    size_t length = wcslen(path);
    if (length >= 7 && path[0] == L'\\' && path[1] == L'\\' && path[2] == L'?' &&
            path[3] == L'\\' && path[5] == L':' && path[6] == L'\\') {
        start = 7;
    } else if (length >= 3 && path[1] == L':' &&
            (path[2] == L'\\' || path[2] == L'/')) {
        start = 3;
    } else {
        return 0;
    }
    wchar_t root_tail = path[start];
    path[start] = L'\0';
    DWORD root_attrs = GetFileAttributesW(path);
    path[start] = root_tail;
    if (root_attrs == INVALID_FILE_ATTRIBUTES ||
            (root_attrs & FILE_ATTRIBUTE_DIRECTORY) == 0 ||
            (root_attrs & FILE_ATTRIBUTE_REPARSE_POINT) != 0) return 0;
    for (size_t i = start; path[i]; ++i) {
        if (path[i] != L'\\' && path[i] != L'/') continue;
        wchar_t saved = path[i];
        path[i] = L'\0';
        DWORD attrs = GetFileAttributesW(path);
        path[i] = saved;
        if (attrs == INVALID_FILE_ATTRIBUTES ||
                (attrs & FILE_ATTRIBUTE_DIRECTORY) == 0 ||
                (attrs & FILE_ATTRIBUTE_REPARSE_POINT) != 0) return 0;
    }
    return 1;
}

/* Legacy name kept as a macro alias so every existing call site
 * (`rt_widen_long_path_rc(...)`) keeps working without a rename pass. */
#define rt_widen_long_path_rc(path) rt_win_long_path_widen(path)

/* POSIX-semantics replace (Windows 10 1809+, NTFS): a destination that a
 * reader holds open with FILE_SHARE_DELETE is unlinked from the namespace and
 * the reader keeps its old bytes, exactly like rename(2). Plain MoveFileExW
 * answers ERROR_ACCESS_DENIED in that case. Layout spelled out locally:
 * FileRenameInfoEx / FILE_RENAME_FLAG_* are missing from older MinGW headers. */
typedef struct RtWinFileRenameInfoEx {
    DWORD Flags;
    HANDLE RootDirectory;
    DWORD FileNameLength;
    WCHAR FileName[1];
} RtWinFileRenameInfoEx;
#define RT_WIN_FILE_RENAME_INFO_EX_CLASS 22
#define RT_WIN_FILE_RENAME_FLAG_REPLACE_IF_EXISTS 0x1
#define RT_WIN_FILE_RENAME_FLAG_POSIX_SEMANTICS 0x2

static inline int rt_win_rename_posix_replace(const wchar_t* wide_old, const wchar_t* wide_new) {
    HANDLE source = CreateFileW(wide_old, DELETE | SYNCHRONIZE,
        FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
        OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    if (source == INVALID_HANDLE_VALUE) return 0;
    size_t name_bytes = wcslen(wide_new) * sizeof(wchar_t);
    size_t total = sizeof(RtWinFileRenameInfoEx) + name_bytes;
    RtWinFileRenameInfoEx* info = (RtWinFileRenameInfoEx*)calloc(1, total);
    int ok = 0;
    DWORD failure = ERROR_NOT_ENOUGH_MEMORY;
    if (info) {
        info->Flags = RT_WIN_FILE_RENAME_FLAG_REPLACE_IF_EXISTS |
            RT_WIN_FILE_RENAME_FLAG_POSIX_SEMANTICS;
        info->RootDirectory = NULL;
        info->FileNameLength = (DWORD)name_bytes;
        memcpy(info->FileName, wide_new, name_bytes);
        ok = SetFileInformationByHandle(source,
            (FILE_INFO_BY_HANDLE_CLASS)RT_WIN_FILE_RENAME_INFO_EX_CLASS,
            info, (DWORD)total) != 0;
        if (!ok) failure = GetLastError();
        free(info);
    }
    CloseHandle(source);
    if (!ok) SetLastError(failure);
    return ok;
}

/*
 * Shared rename/move: MoveFileExW(MOVEFILE_REPLACE_EXISTING) for a FILE
 * destination, matching the POSIX rename(2) / Rust std::fs::rename contract
 * every caller here already assumes; plain MoveFileExW (flags 0) for a
 * DIRECTORY destination, since MOVEFILE_REPLACE_EXISTING is rejected for
 * directory moves (observed: SCV snapshot staging -> snapshots/<rev> failed
 * "snapshot-publish-failed" with the replace flag set). Both old_path and
 * new_path are narrow (UTF-8) paths; this widens and long-path-normalizes
 * both before the call. Falls back to plain CRT rename() only when a path
 * cannot be widened (never silently for the "destination exists" case, which
 * is the entire reason this helper exists). Returns nonzero on success. */
typedef enum RtWinRenameErrorDomain {
    RT_WIN_RENAME_ERROR_NONE = 0,
    RT_WIN_RENAME_ERROR_CRT,
    RT_WIN_RENAME_ERROR_WIN32
} RtWinRenameErrorDomain;

typedef struct RtWinRenameError {
    RtWinRenameErrorDomain domain;
    unsigned long code;
} RtWinRenameError;

/* Capture the failing operation before free/CloseHandle can overwrite it.
 * Ordinary callers retain the existing bool-only wrapper. */
static inline int rt_win_long_path_rename_with_error(const char* old_path,
        const char* new_path, RtWinRenameError* failure) {
    wchar_t* wide_old = rt_win_long_path_widen(old_path);
    wchar_t* wide_new = wide_old ? rt_win_long_path_widen(new_path) : NULL;
    if (wide_old && wide_new) {
        DWORD attrs = GetFileAttributesW(wide_old);
        DWORD flags = (attrs != INVALID_FILE_ATTRIBUTES &&
                       (attrs & FILE_ATTRIBUTE_DIRECTORY)) ? 0 : MOVEFILE_REPLACE_EXISTING;
        BOOL ok = MoveFileExW(wide_old, wide_new, flags);
        if (!ok) {
            DWORD code = GetLastError();
            if (flags != 0 && code == ERROR_ACCESS_DENIED) {
                ok = rt_win_rename_posix_replace(wide_old, wide_new);
                if (!ok) code = GetLastError();
            }
            if (!ok && failure) {
                failure->domain = RT_WIN_RENAME_ERROR_WIN32;
                failure->code = code;
            }
        }
        free(wide_old); free(wide_new);
        return ok != 0;
    }
    free(wide_old); free(wide_new);
    int ok = rename(old_path, new_path) == 0;
    if (!ok && failure) {
        failure->domain = RT_WIN_RENAME_ERROR_CRT;
        failure->code = (unsigned long)errno;
    }
    return ok;
}

static inline int rt_win_long_path_rename(const char* old_path, const char* new_path) {
    return rt_win_long_path_rename_with_error(old_path, new_path, NULL);
}

/* Read-only fopen replacement that opens with FILE_SHARE_DELETE.
 *
 * CRT fopen()/_wfopen() share READ|WRITE but not DELETE, so while any reader
 * holds a cache file open, a producer's MoveFileExW(REPLACE_EXISTING) over it
 * fails with a sharing violation and the refresh is silently lost (review
 * cache_build_review_and_portability_2026-10-24 P1). With FILE_SHARE_DELETE
 * the rename succeeds and this reader keeps reading the old bytes to EOF --
 * the POSIX rename(2) contract every caller assumes. Long-path aware. */
#include <io.h>
#include <fcntl.h>
#if defined(_MSC_VER) || defined(_UCRT)
#include <share.h>
#endif
static inline FILE* rt_win_fopen_read_shared(const char* path) {
    wchar_t* wide = rt_win_long_path_widen(path);
    if (!wide) {
#if defined(_MSC_VER) || defined(_UCRT)
        return _fsopen(path, "rb", _SH_DENYNO);
#else
        return fopen(path, "rb");
#endif
    }
    HANDLE handle = CreateFileW(wide, GENERIC_READ,
        FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
        OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    free(wide);
    if (handle == INVALID_HANDLE_VALUE) return NULL;
    int fd = _open_osfhandle((intptr_t)handle, _O_RDONLY | _O_BINARY);
    if (fd < 0) { CloseHandle(handle); return NULL; }
    FILE* file = _fdopen(fd, "rb");
    if (!file) _close(fd);
    return file;
}

#endif /* _WIN32 */

#endif /* SIMPLE_RUNTIME_WIN_LONG_PATH_H */
