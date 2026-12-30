/* runtime_file_copy_publish_impl.h -- private copy/publish bodies shared by
 * runtime.c (weak SPL_RUNTIME_NATIVE_TWIN copies) and runtime_native.c.
 *
 * Not a public header: include it once per translation unit, after the
 * system headers (<stdio.h>; on _WIN32 <windows.h>; on POSIX <fcntl.h>,
 * <sys/stat.h>, <unistd.h>, and <sys/syscall.h> on Linux). Everything here is
 * static inline. The exported rt_file_copy / rt_file_copy_create_excl_no_follow
 * / rt_file_publish_noreplace entry points stay hand-written in each includer:
 * they keep their own (ptr, len) path decode, their own fopen spelling
 * (fopen vs rt_crt_fopen), their own path ownership (stack vs malloc), and on
 * Windows pass their own widen and diagnostic hooks, because those differ
 * between the two files. Only the byte-identical bodies live here. */
#ifndef SIMPLE_RUNTIME_FILE_COPY_PUBLISH_IMPL_H
#define SIMPLE_RUNTIME_FILE_COPY_PUBLISH_IMPL_H

#include <stdint.h>
#include <stdio.h>

/* Stream-copy an opened source to an opened destination, then flush, then
 * (POSIX) apply the source's ordinary permission bits, then close both.
 * Takes ownership of both FILE handles. Returns 1 on success, 0 otherwise. */
static inline int spl_file_copy_streams_close(FILE* in, FILE* out,
                                                  unsigned int source_mode) {
    int ok = 1;
    int cloned = 0;
#if defined(__linux__) && defined(FICLONE)
    /* Prefer O(1) CoW block-clone on reflink filesystems (btrfs/XFS) before
     * falling back to userspace stream copy; both streams are freshly opened
     * at offset 0 with empty stdio buffers, and fchmod below preserves mode. */
    if (S_ISREG(source_mode) && ioctl(fileno(out), FICLONE, fileno(in)) == 0) {
        cloned = 1;
    }
#endif
    if (!cloned) {
        uint8_t buf[65536];
        size_t got;
        while ((got = fread(buf, 1, sizeof(buf), in)) > 0) {
            if (fwrite(buf, 1, got, out) != got) { ok = 0; break; }
        }
        if (ferror(in) || fflush(out) != 0) ok = 0;
    }
#if !defined(_WIN32)
    /* BuildRunner publishes this copy as the executable artifact. Preserve
     * ordinary permissions from the opened source, independent of umask or
     * an existing destination's mode; never propagate privilege bits. Apply
     * only after the bytes are flushed, through the already-open destination. */
    if (ok && fchmod(fileno(out), (mode_t)(source_mode & 0777)) != 0) ok = 0;
#else
    (void)source_mode;
#endif
    if (fclose(out) != 0) ok = 0;
    if (fclose(in) != 0) ok = 0;
    return ok;
}

#if !defined(_WIN32) && defined(O_NOFOLLOW)
/* EINTR-safe read/write copy between two opened descriptors, then fsync the
 * destination, then close both. Takes ownership of both descriptors. The
 * caller unlinks the destination when this returns 0. */
static inline int spl_file_copy_fds_close(int input, int output) {
    int ok = 1;
    int cloned = 0;
#if defined(__linux__) && defined(FICLONE)
    if (ioctl(output, FICLONE, input) == 0) {
        cloned = 1;
    }
#endif
    if (!cloned) {
        unsigned char buffer[65536];
        for (;;) {
            ssize_t count = read(input, buffer, sizeof(buffer));
            if (count == 0) break;
            if (count < 0) {
                if (errno == EINTR) continue;
                ok = 0; break;
            }
            ssize_t offset = 0;
            while (offset < count) {
                ssize_t written = write(output, buffer + offset,
                    (size_t)(count - offset));
                if (written < 0 && errno == EINTR) continue;
                if (written <= 0) { ok = 0; break; }
                offset += written;
            }
            if (!ok) break;
        }
    }
    if (ok && fsync(output) != 0) ok = 0;
    if (close(output) != 0) ok = 0;
    if (close(input) != 0) ok = 0;
    return ok;
}
#endif

#if defined(_WIN32)
/* No-replace publish of `staged` at `destination`: 1 published, 0 the
 * destination already exists, -1 any other failure. `widen` returns a
 * malloc'd extended-length wide path (or NULL); `diag` names the failing
 * step. MoveFileExA is an ANSI entry point capped at MAX_PATH; the AOT
 * native-build cache path routinely exceeds it, so the wide call comes first
 * and the ANSI call is only the fallback when widening fails. */
static inline int64_t spl_file_publish_noreplace_win(
        const char* staged, const char* destination,
        wchar_t* (*widen)(const char*),
        void (*diag)(const char*, const char*)) {
    {
        wchar_t* wide_staged = widen(staged);
        wchar_t* wide_dest = wide_staged ? widen(destination) : NULL;
        if (wide_staged && wide_dest) {
            BOOL ok = MoveFileExW(wide_staged, wide_dest, MOVEFILE_WRITE_THROUGH);
            DWORD werror = ok ? 0 : GetLastError();
            free(wide_staged); free(wide_dest);
            if (ok) return 1;
            if (werror == ERROR_ALREADY_EXISTS || werror == ERROR_FILE_EXISTS) return 0;
            diag("rt_file_publish_noreplace MoveFileExW", destination);
            return -1;
        }
        free(wide_staged); free(wide_dest);
    }
    if (MoveFileExA(staged, destination, MOVEFILE_WRITE_THROUGH)) return 1;
    {
        DWORD error = GetLastError();
        if (error == ERROR_ALREADY_EXISTS || error == ERROR_FILE_EXISTS) return 0;
        diag("rt_file_publish_noreplace MoveFileExA", destination);
        return -1;
    }
}
#elif !defined(__simpleos__)
/* POSIX no-replace publish: renameat2(RENAME_NOREPLACE) on Linux,
 * renamex_np(RENAME_EXCL) on macOS, else link+unlink for a regular file.
 * Same 1 / 0 / -1 contract as the Windows body. Not built for SimpleOS,
 * whose caller in runtime_native.c refuses publication outright (SOSIX has
 * no atomic no-replace primitive yet). */
static inline int64_t spl_file_publish_noreplace_posix(
        const char* staged, const char* destination) {
#if defined(__linux__) && defined(SYS_renameat2)
    if (syscall(SYS_renameat2, AT_FDCWD, staged, AT_FDCWD, destination, 1) == 0) return 1;
    if (errno == EEXIST) return 0;
    if (errno != ENOSYS && errno != EINVAL) return -1;
#endif
#if defined(__APPLE__)
    /* Preserve no-replace semantics for both files and directories. */
    if (renamex_np(staged, destination, RENAME_EXCL) == 0) return 1;
    if (errno == EEXIST) return 0;
    if (errno != ENOTSUP && errno != EOPNOTSUPP && errno != EINVAL) return -1;
#endif
    struct stat source_stat;
    if (lstat(staged, &source_stat) != 0 || !S_ISREG(source_stat.st_mode)) return -1;
    if (link(staged, destination) != 0) return errno == EEXIST ? 0 : -1;
    /* Publication is complete once link succeeds. Cleanup failure leaves the
     * staged alias behind but must not misreport or roll back visible output. */
    (void)unlink(staged);
    return 1;
}
#endif

#endif /* SIMPLE_RUNTIME_FILE_COPY_PUBLISH_IMPL_H */
