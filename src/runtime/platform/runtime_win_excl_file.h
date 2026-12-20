/* Windows implementations of the M3 exclusive, no-follow copy and hard-link
 * primitives (rt_file_copy_create_excl_no_follow /
 * rt_file_link_create_excl_no_follow). Shared by runtime.c and
 * runtime_native.c; mirrors the POSIX O_EXCL|O_NOFOLLOW and link()+inode
 * recheck semantics:
 *   - the source is opened with FILE_FLAG_OPEN_REPARSE_POINT and must be a
 *     regular file (no reparse point, no directory);
 *   - the copy destination is created with CREATE_NEW (an existing name of any
 *     kind, including a symlink, is refused, and the reparse flag stops a
 *     dangling link being followed);
 *   - the link is made with CreateHardLinkW (refuses an existing name) and then
 *     re-opened no-follow and must share the source's volume serial + file id,
 *     otherwise it is removed.
 * Inputs are UTF-8 paths already length-checked by the caller. */
#ifndef RT_WIN_EXCL_FILE_H
#define RT_WIN_EXCL_FILE_H

#if defined(_WIN32)
#include <stdint.h>
#include <stdlib.h>
#include <wchar.h>
#include <windows.h>
#include <winioctl.h>
#include "runtime_win_long_path.h"

/* Block-clone definitions are ABI-fixed by the OS but missing from older
 * Windows SDKs and the llvm-mingw winioctl.h, so provide them locally. */
#ifndef FSCTL_DUPLICATE_EXTENTS_TO_FILE
#define FSCTL_DUPLICATE_EXTENTS_TO_FILE \
    CTL_CODE(FILE_DEVICE_FILE_SYSTEM, 209, METHOD_BUFFERED, FILE_WRITE_DATA)
#endif
typedef struct _RT_WIN_DUPE_EXTENTS_DATA {
    HANDLE SourceFileHandle;
    LARGE_INTEGER SourceStartOffset;
    LARGE_INTEGER TargetStartOffset;
    LARGE_INTEGER ByteCount;
} RT_WIN_DUPE_EXTENTS_DATA;

static inline HANDLE rt_win_excl_open_regular_no_follow(
        const wchar_t* wide, BY_HANDLE_FILE_INFORMATION* info) {
    HANDLE h = CreateFileW(wide, GENERIC_READ,
        FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
        OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL | FILE_FLAG_OPEN_REPARSE_POINT,
        NULL);
    if (h == INVALID_HANDLE_VALUE) return INVALID_HANDLE_VALUE;
    if (!GetFileInformationByHandle(h, info) ||
            (info->dwFileAttributes &
                (FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DIRECTORY))) {
        CloseHandle(h);
        return INVALID_HANDLE_VALUE;
    }
    return h;
}

static inline int rt_win_file_copy_create_excl_no_follow(
        const char* source, const char* destination) {
    wchar_t* wsrc = rt_win_long_path_widen(source);
    wchar_t* wdst = rt_win_long_path_widen(destination);
    int ok = 0;
    HANDLE in = INVALID_HANDLE_VALUE;
    HANDLE out = INVALID_HANDLE_VALUE;
    if (!wsrc || !wdst) goto done;
    BY_HANDLE_FILE_INFORMATION info;
    in = rt_win_excl_open_regular_no_follow(wsrc, &info);
    if (in == INVALID_HANDLE_VALUE) goto done;
    out = CreateFileW(wdst, GENERIC_WRITE, 0, NULL, CREATE_NEW,
        FILE_ATTRIBUTE_NORMAL | FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    if (out == INVALID_HANDLE_VALUE) goto done;
    {
        unsigned char buffer[65536];
        ok = 1;
        for (;;) {
            DWORD count = 0;
            if (!ReadFile(in, buffer, (DWORD)sizeof(buffer), &count, NULL)) {
                ok = 0; break;
            }
            if (count == 0) break;
            DWORD offset = 0;
            while (offset < count) {
                DWORD written = 0;
                if (!WriteFile(out, buffer + offset, count - offset, &written,
                        NULL) || written == 0) { ok = 0; break; }
                offset += written;
            }
            if (!ok) break;
        }
        if (ok && !FlushFileBuffers(out)) ok = 0;
        if (!CloseHandle(out)) ok = 0;
        out = INVALID_HANDLE_VALUE;
        if (!CloseHandle(in)) ok = 0;
        in = INVALID_HANDLE_VALUE;
        if (!ok) DeleteFileW(wdst);
    }
done:
    if (in != INVALID_HANDLE_VALUE) CloseHandle(in);
    free(wsrc);
    free(wdst);
    return ok;
}

static inline int rt_win_file_link_create_excl_no_follow(
        const char* source, const char* destination) {
    wchar_t* wsrc = rt_win_long_path_widen(source);
    wchar_t* wdst = rt_win_long_path_widen(destination);
    int ok = 0;
    HANDLE in = INVALID_HANDLE_VALUE;
    if (!wsrc || !wdst) goto done;
    BY_HANDLE_FILE_INFORMATION src_info;
    in = rt_win_excl_open_regular_no_follow(wsrc, &src_info);
    if (in == INVALID_HANDLE_VALUE) goto done;
    if (!CreateHardLinkW(wdst, wsrc, NULL)) goto done;
    {
        BY_HANDLE_FILE_INFORMATION dst_info;
        HANDLE check = rt_win_excl_open_regular_no_follow(wdst, &dst_info);
        int closed = check != INVALID_HANDLE_VALUE && CloseHandle(check);
        ok = closed &&
            dst_info.dwVolumeSerialNumber == src_info.dwVolumeSerialNumber &&
            dst_info.nFileIndexHigh == src_info.nFileIndexHigh &&
            dst_info.nFileIndexLow == src_info.nFileIndexLow;
        if (!ok) DeleteFileW(wdst);
    }
done:
    if (in != INVALID_HANDLE_VALUE) CloseHandle(in);
    free(wsrc);
    free(wdst);
    return ok;
}

/* Block-clone (copy-on-write) share of one regular file into a new name via
 * FSCTL_DUPLICATE_EXTENTS_TO_FILE (ReFS / Dev Drive). The source admission is
 * the same as the link twin (regular, no reparse point at the final
 * component); sparse, compressed, and encrypted sources are rejected upfront.
 * The destination is CREATE_NEW, so an existing name of any kind is refused
 * and never overwritten. True only when every source byte is cloned; a volume
 * without block-clone support, a cross-volume pair, or any other refusal
 * answers 0 with no destination left behind, and callers fall back to a byte
 * copy. An empty source clones to the empty destination without the ioctl.
 * For non-empty sources, ReFS requires destination EndOfFile to be set before
 * the ioctl and ByteCount to be a multiple of the volume cluster size, so the
 * destination is extended to align_up(size, cluster), cloned, and truncated
 * back to the exact source length when rounded != size. */
static inline ULONGLONG rt_win_volume_cluster_size(
        HANDLE hfile, const wchar_t* wpath) {
    DWORD needed = 0;
    wchar_t* final_buf = NULL;
    const wchar_t* query = wpath;
    size_t len;
    size_t base_len;
    DWORD buf_cap;
    wchar_t* vol;
    DWORD spc = 0;
    DWORD bps = 0;
    if (hfile != INVALID_HANDLE_VALUE) {
        needed = GetFinalPathNameByHandleW(hfile, NULL, 0, 0);
        if (needed > 0) {
            final_buf = (wchar_t*)malloc(((size_t)needed + 1) * sizeof(wchar_t));
            if (final_buf) {
                DWORD got = GetFinalPathNameByHandleW(
                    hfile, final_buf, needed + 1, 0);
                if (got > 0 && got <= needed) {
                    query = final_buf;
                }
            }
        }
    }
    len = wcslen(query);
    base_len = len < MAX_PATH ? (size_t)MAX_PATH : len;
    buf_cap = (DWORD)(base_len + 2);
    if (base_len + 2 < base_len || (size_t)buf_cap != base_len + 2) {
        free(final_buf);
        return 0;
    }
    vol = (wchar_t*)malloc((size_t)buf_cap * sizeof(wchar_t));
    if (!vol) {
        free(final_buf);
        return 0;
    }
    if (!GetVolumePathNameW(query, vol, buf_cap) ||
            !GetDiskFreeSpaceW(vol, &spc, &bps, NULL, NULL) ||
            spc == 0 || bps == 0) {
        free(vol);
        free(final_buf);
        return 0;
    }
    free(vol);
    free(final_buf);
    return (ULONGLONG)spc * (ULONGLONG)bps;
}

static inline int rt_win_file_clone_extents(
        const char* source, const char* destination) {
    wchar_t* wsrc = rt_win_long_path_widen(source);
    wchar_t* wdst = rt_win_long_path_widen(destination);
    int ok = 0;
    HANDLE in = INVALID_HANDLE_VALUE;
    HANDLE out = INVALID_HANDLE_VALUE;
    if (!wsrc || !wdst) goto done;
    BY_HANDLE_FILE_INFORMATION info;
    in = rt_win_excl_open_regular_no_follow(wsrc, &info);
    if (in == INVALID_HANDLE_VALUE) goto done;
    if ((info.dwFileAttributes &
            (FILE_ATTRIBUTE_SPARSE_FILE | FILE_ATTRIBUTE_COMPRESSED |
             FILE_ATTRIBUTE_ENCRYPTED)) != 0) {
        goto done;
    }
    out = CreateFileW(wdst, GENERIC_WRITE, 0, NULL, CREATE_NEW,
        FILE_ATTRIBUTE_NORMAL | FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    if (out == INVALID_HANDLE_VALUE) goto done;
    {
        LARGE_INTEGER size;
        ok = GetFileSizeEx(in, &size) != 0;
        if (ok && size.QuadPart > 0) {
            ULONGLONG cluster = rt_win_volume_cluster_size(out, wdst);
            ULONGLONG u_size = (ULONGLONG)size.QuadPart;
            ULONGLONG rem = cluster ? (u_size % cluster) : 0;
            ULONGLONG pad = rem ? (cluster - rem) : 0;
            ULONGLONG rounded = u_size;
            if (cluster == 0 ||
                    pad > (ULONGLONG)INT64_MAX ||
                    u_size > (ULONGLONG)INT64_MAX - pad) {
                ok = 0;
            } else {
                FILE_END_OF_FILE_INFO eof;
                RT_WIN_DUPE_EXTENTS_DATA dup_extents;
                DWORD returned = 0;
                rounded = u_size + pad;
                eof.EndOfFile.QuadPart = (LONGLONG)rounded;
                ok = SetFileInformationByHandle(
                    out, FileEndOfFileInfo, &eof, (DWORD)sizeof(eof)) != 0;
                if (ok) {
                    ZeroMemory(&dup_extents, sizeof(dup_extents));
                    dup_extents.SourceFileHandle = in;
                    dup_extents.SourceStartOffset.QuadPart = 0;
                    dup_extents.TargetStartOffset.QuadPart = 0;
                    dup_extents.ByteCount.QuadPart = (LONGLONG)rounded;
                    ok = DeviceIoControl(out, FSCTL_DUPLICATE_EXTENTS_TO_FILE,
                        &dup_extents, (DWORD)sizeof(dup_extents), NULL, 0,
                        &returned, NULL) != 0;
                }
                if (ok && rounded != u_size) {
                    eof.EndOfFile = size;
                    ok = SetFileInformationByHandle(
                        out, FileEndOfFileInfo, &eof, (DWORD)sizeof(eof)) != 0;
                }
            }
        }
        if (ok && !FlushFileBuffers(out)) ok = 0;
        if (!CloseHandle(out)) ok = 0;
        out = INVALID_HANDLE_VALUE;
        if (!ok) DeleteFileW(wdst);
    }
done:
    if (in != INVALID_HANDLE_VALUE) CloseHandle(in);
    if (out != INVALID_HANDLE_VALUE) CloseHandle(out);
    free(wsrc);
    free(wdst);
    return ok;
}
#endif /* _WIN32 */
#endif /* RT_WIN_EXCL_FILE_H */
