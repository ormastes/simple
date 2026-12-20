/* runtime_dynload_snapshot_private.h -- Linux memfd snapshot of a provider
 * library (plus the dlsym/dlclose platform cores, see the end), shared by runtime_dynload.c (owner) and runtime_native.c (the
 * !SIMPLE_RUNTIME_DYNLOAD_OWNER fallback copy of spl_dynlib_snapshot_linux).
 *
 * Not a public header: include it once per translation unit, after <errno.h>,
 * <fcntl.h>, <stdint.h>, <sys/stat.h>, <sys/syscall.h>, <linux/memfd.h> and
 * <unistd.h>. Everything here is static; the memfd part is empty off Linux.
 *
 * The two includers differ only in how they decode the path argument
 * (owner: borrowed rt_interp_cstr; fallback: rt_text_cstr_dup + free) and in
 * the fd-floor lock they take afterwards, so the shared part is exactly the
 * copy-and-seal step below. runtime_dynload.c's GPU-provider admission path
 * (simple_gpu_snapshot_linux_v1) is the third caller, under its own memfd name.
 * Pinned by src/runtime/test/rt_dynload_snapshot_private_selfcheck.c.
 */
#ifndef SIMPLE_RUNTIME_DYNLOAD_SNAPSHOT_PRIVATE_H
#define SIMPLE_RUNTIME_DYNLOAD_SNAPSHOT_PRIVATE_H

#if defined(__linux__)
#define SIMPLE_DYNLOAD_SNAPSHOT_MAX_BYTES UINT64_C(1073741824)

/* Copies the regular file at `path` (no symlink follow, <= 1 GiB) into a fresh
 * memfd named `memfd_name` (visible only in /proc) and seals it against
 * write/grow/shrink/reseal. Returns the memfd, or -1 with no fd leaked.
 * Rewound to offset 0. */
static int simple_dynload_snapshot_memfd_linux_v1(const char* path,
                                                  const char* memfd_name) {
    int source = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (source < 0) return -1;
    struct stat source_stat;
    if (fstat(source, &source_stat) != 0 || !S_ISREG(source_stat.st_mode) ||
        source_stat.st_size < 0 ||
        (uint64_t)source_stat.st_size > SIMPLE_DYNLOAD_SNAPSHOT_MAX_BYTES) {
        close(source);
        return -1;
    }
    int snapshot = (int)syscall(SYS_memfd_create, memfd_name,
                                MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (snapshot < 0) { close(source); return -1; }
    uint8_t buffer[65536];
    uint64_t total = 0;
    for (;;) {
        ssize_t got = read(source, buffer, sizeof(buffer));
        if (got == 0) break;
        if (got < 0) {
            if (errno == EINTR) continue;
            close(source); close(snapshot); return -1;
        }
        if ((uint64_t)got > SIMPLE_DYNLOAD_SNAPSHOT_MAX_BYTES - total) {
            close(source); close(snapshot); return -1;
        }
        total += (uint64_t)got;
        ssize_t offset = 0;
        while (offset < got) {
            ssize_t put = write(snapshot, buffer + offset, (size_t)(got - offset));
            if (put < 0 && errno == EINTR) continue;
            if (put <= 0) { close(source); close(snapshot); return -1; }
            offset += put;
        }
    }
    if (total != (uint64_t)source_stat.st_size || close(source) != 0 ||
        lseek(snapshot, 0, SEEK_SET) < 0 ||
        fcntl(snapshot, F_ADD_SEALS,
              F_SEAL_WRITE | F_SEAL_GROW | F_SEAL_SHRINK | F_SEAL_SEAL) != 0) {
        close(snapshot);
        return -1;
    }
    return snapshot;
}
#endif /* __linux__ */

/* Bodies of spl_dlopen_checked / spl_dlsym_checked / spl_dlsym_process_checked
 * / spl_dlclose, shared by the same two includers. Each caller only decodes the
 * Simple string argument to a C string (owner: borrowed rt_interp_cstr;
 * fallback: rt_text_cstr_dup, freed after the call) and passes it in. Status
 * codes are the public ones: 0 = OK, 1 = bad argument, 2 = load failed,
 * 3 = symbol not found. On Windows the includer must declare
 * `static HMODULE runtime_dynload_open_utf8(const char *path)` before the
 * include (each lane keeps its own loader-path policy). Only compiled when the
 * includer has the loader API in scope (<windows.h> or <dlfcn.h>), so the
 * Linux memfd selfcheck, which includes neither, is unaffected. */
#if defined(_WIN32) || defined(RTLD_NOW)
static inline int64_t simple_dynload_open_checked_v1(const char* path,
                                                     int64_t* out_handle) {
    if (!out_handle) return 1;
    *out_handle = 0;
    if (!path || !path[0]) return 1;
#ifdef _WIN32
    HMODULE handle = runtime_dynload_open_utf8(path);
#else
    void* handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
#endif
    if (!handle) return 2;
    *out_handle = (int64_t)(intptr_t)handle;
    return 0;
}

static inline int64_t simple_dynload_sym_checked_v1(int64_t handle,
                                                    const char* name,
                                                    int64_t* out_symbol) {
    if (!out_symbol) return 1;
    *out_symbol = 0;
    if (!handle || !name || !name[0]) return 1;
#ifdef _WIN32
    FARPROC symbol = GetProcAddress((HMODULE)(intptr_t)handle, name);
#else
    void* symbol = dlsym((void*)(intptr_t)handle, name);
#endif
    if (!symbol) return 3;
    *out_symbol = (int64_t)(intptr_t)symbol;
    return 0;
}

static inline int64_t simple_dynload_process_sym_checked_v1(const char* name,
                                                            int64_t* out_symbol) {
    if (!out_symbol) return 1;
    *out_symbol = 0;
    if (!name || !name[0]) return 1;
#ifdef _WIN32
    HMODULE process = GetModuleHandleA(NULL);
    if (!process) return 3;
    FARPROC symbol = GetProcAddress(process, name);
#else
    void* symbol = dlsym(RTLD_DEFAULT, name);
#endif
    if (!symbol) return 3;
    *out_symbol = (int64_t)(intptr_t)symbol;
    return 0;
}

static inline int64_t simple_dynload_close_v1(int64_t handle) {
    if (!handle) return -1;
#ifdef _WIN32
    return FreeLibrary((HMODULE)(intptr_t)handle) ? 0 : -1;
#else
    return (int64_t)dlclose((void*)(intptr_t)handle);
#endif
}
#endif /* _WIN32 || RTLD_NOW */

#endif /* SIMPLE_RUNTIME_DYNLOAD_SNAPSHOT_PRIVATE_H */
