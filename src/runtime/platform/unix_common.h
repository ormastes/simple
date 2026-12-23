/*
 * Shared POSIX implementation — Linux, macOS, FreeBSD.
 *
 * Included by platform_linux.h / platform_macos.h / platform_freebsd.h /
 * platform_openbsd.h / platform_netbsd.h
 * AFTER they define any platform-specific feature-test macros.
 */
#ifndef SPL_UNIX_COMMON_H
#define SPL_UNIX_COMMON_H

/* Defined by runtime.c (the only includer); see the comment there. */
#ifndef SPL_RUNTIME_NATIVE_TWIN
#define SPL_RUNTIME_NATIVE_TWIN
#endif
#ifndef SPL_RUNTIME_OWNER_TWIN
#define SPL_RUNTIME_OWNER_TWIN
#endif

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#ifndef _BSD_SOURCE
#define _BSD_SOURCE
#endif

/* POSIX headers */
#include "../runtime_oom_private.h"
#include <ftw.h>
#include <sys/file.h>
#include <fcntl.h>
#include <unistd.h>
#include <dlfcn.h>
#include <sys/mman.h>
#include <string.h>
#include <time.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <spawn.h>
#include <signal.h>
#include <dirent.h>
#include <errno.h>
#include <limits.h>

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/stat.h>
#if defined(__APPLE__)
#include <libproc.h>
#include <crt_externs.h>
#include "runtime_spawn_async_macos.h"
#endif

/* ----------------------------------------------------------------
 * Directory Operations
 * ---------------------------------------------------------------- */

static int unlink_cb(const char *fpath, const struct stat *sb,
                     int typeflag, struct FTW *ftwbuf) {
    (void)sb; (void)typeflag; (void)ftwbuf;
    return remove(fpath);
}

/* mkdir one component; an existing path counts only when it is a directory. */
static int rt_unix_mkdir_one(const char* path) {
    if (mkdir(path, 0755) == 0) return 1;
    if (errno != EEXIST) return 0;
    struct stat st;
    return stat(path, &st) == 0 && S_ISDIR(st.st_mode);
}

/* C-string worker. The public rt_dir_* entry point lives in runtime.c and
 * converts the compiler's (ptr, len) `text` pair before calling this; a Simple
 * `text` is not NUL-terminated. See rt_text_arg_to_path in runtime.c. */
SPL_RUNTIME_NATIVE_TWIN bool rt_dir_create_cpath(const char* path, bool recursive) {
    if (!path) return false;
    
    if (!recursive) {
        return mkdir(path, 0755) == 0 || errno == EEXIST;
    }
    
    /* Recursive mkdir -p logic */
    char tmp[PATH_MAX];
    char* p = NULL;
    size_t len;
    
    len = strlen(path);
    if (len == 0) return false;
    if (len >= sizeof(tmp)) return false;
    
    strncpy(tmp, path, sizeof(tmp) - 1);
    tmp[sizeof(tmp) - 1] = '\0';
    
    /* Remove trailing slash (but keep the root itself) */
    if (len > 1 && tmp[len - 1] == '/') {
        tmp[len - 1] = '\0';
    }
    
    /* Create parent directories */
    for (p = tmp + 1; *p; p++) {
        if (*p == '/') {
            *p = '\0';
            if (!rt_unix_mkdir_one(tmp)) {
                return false;
            }
            *p = '/';
        }
    }
    
    /* Create final directory */
    return rt_unix_mkdir_one(tmp) != 0;
}

/* C-string worker. The public rt_dir_list entry point lives in runtime.c and
 * converts the compiler's (ptr, len) `text` pair before calling this.
 *
 * This used to BE `rt_dir_list`, which was catastrophic: runtime_sffi.rs:1888
 * declares rt_dir_list as `(path_ptr, path_len) -> RuntimeValue`, so the
 * compiler passed a LENGTH where this signature reads an `int64_t* out_count`
 * and wrote through it -- an immediate SIGSEGV, reproduced in all three C link
 * orders, for an existing directory AND a missing one. The arities happened to
 * match (2 and 2), which is why the extern ABI gate's arity check never saw it;
 * only the return-class check (const char** vs I64) flagged the row. */
const char** rt_dir_list_cpath(const char* path, int64_t* out_count) {
    if (!path || !out_count) {
        if (out_count) *out_count = 0;
        return NULL;
    }
    
    DIR* dir = opendir(path);
    if (!dir) {
        *out_count = 0;
        return NULL;
    }
    
    /* Count entries (excluding . and ..) */
    int64_t count = 0;
    struct dirent* ent;
    while ((ent = readdir(dir)) != NULL) {
        if (strcmp(ent->d_name, ".") != 0 && strcmp(ent->d_name, "..") != 0) {
            count++;
        }
    }
    
    if (count == 0) {
        const char** empty = rt_oom_malloc("directory listing", sizeof(char*));
        empty[0] = NULL;
        closedir(dir);
        *out_count = 0;
        return empty;
    }
    
    /* Allocate array (null-terminated) */
    const char** result = rt_oom_malloc("directory listing", sizeof(char*) * (count + 1));
    
    /* Read entries again */
    rewinddir(dir);
    int64_t i = 0;
    while ((ent = readdir(dir)) != NULL && i < count) {
        if (strcmp(ent->d_name, ".") != 0 && strcmp(ent->d_name, "..") != 0) {
            result[i++] = rt_oom_strdup("directory listing", ent->d_name);
        }
    }
    result[count] = NULL;
    closedir(dir);
    
    *out_count = count;
    return result;
}

void rt_dir_list_free(const char** entries, int64_t count) {
    rt__shared_dir_list_free(entries, count);
}

/* C-string worker. The public rt_dir_* entry point lives in runtime.c and
 * converts the compiler's (ptr, len) `text` pair before calling this; a Simple
 * `text` is not NUL-terminated. See rt_text_arg_to_path in runtime.c. */
bool rt_dir_remove_all_cpath(const char* path) {
    if (!path) return false;
    /* Refuse a non-directory ROOT (Rust seed and core-C parity); a root
     * symlink is still unlinked unfollowed (FTW_PHYS), as before. */
    struct stat root_metadata;
    if (lstat(path, &root_metadata) == 0 && !S_ISDIR(root_metadata.st_mode) &&
            !S_ISLNK(root_metadata.st_mode))
        return false;
    return nftw(path, unlink_cb, 64, FTW_DEPTH | FTW_PHYS) == 0;
}

/* ----------------------------------------------------------------
 * File Locking
 * ---------------------------------------------------------------- */

SPL_RUNTIME_NATIVE_TWIN int64_t rt_file_lock(const uint8_t* path_ptr, uint64_t path_len, int64_t timeout_secs) {
    /* Raw (ptr, len) `text` ABI per runtime.h: rt_file_lock IS in
     * text_arg_indices, so the caller splits `text` into two words. */
    if (!path_ptr || path_len == 0 || path_len >= 4096) return -1;
    char path[4096];
    memcpy(path, path_ptr, (size_t)path_len);
    path[path_len] = 0;  /* NUL-terminate */

    /* O_CLOEXEC: a spawned child must not inherit (and so keep) the lock. */
    int fd = open(path, O_RDWR | O_CREAT | O_CLOEXEC, 0644);
    if (fd < 0) return -1;

    if (timeout_secs <= 0) {
        int result = flock(fd, LOCK_EX | LOCK_NB);
        if (result == 0) return fd;
        close(fd);
        return -1;
    }

    int64_t timeout_ms = timeout_secs > (INT64_MAX / 1000) ? INT64_MAX : timeout_secs * 1000;
    const int64_t sleep_ms = 50;
    struct timespec req;
    req.tv_sec = 0;
    req.tv_nsec = sleep_ms * 1000000LL;

    int64_t waited_ms = 0;
    while (waited_ms <= timeout_ms) {
        int result = flock(fd, LOCK_EX | LOCK_NB);
        if (result == 0) return fd;
        if (errno != EWOULDBLOCK && errno != EAGAIN && errno != EINTR) {
            close(fd);
            return -1;
        }
        if (waited_ms >= timeout_ms) break;
        nanosleep(&req, NULL);
        waited_ms += sleep_ms;
    }

    close(fd);
    return -1;
}

SPL_RUNTIME_NATIVE_TWIN bool rt_file_unlock(int64_t handle) {
    if (handle < 0) return false;
    bool unlocked = flock((int)handle, LOCK_UN) == 0;
    bool closed = close((int)handle) == 0;
    return unlocked && closed;
}

/* ----------------------------------------------------------------
 * Offset-based File I/O
 * ---------------------------------------------------------------- */

/* SFFI_LEGACY_UNSAFE: mixed static/heap ownership; checked managed-text callers
 * must not bind this compatibility export. */
SPL_RUNTIME_NATIVE_TWIN const char* rt_file_read_text_at(const char* path, int64_t offset, int64_t size) {
    /* Tagged text or char*, like the runtime_native.c twin. */
    const uint8_t* text_bytes = rt_string_data((int64_t)(uintptr_t)path);
    if (text_bytes) path = (const char*)text_bytes;
    if (!path || size <= 0 || offset < 0) return "";

    int fd = open(path, O_RDONLY);
    if (fd < 0) return "";

    /* Allocate buffer with null terminator */
    char* buffer = (char*)rt_oom_malloc("file read", (size_t)size + 1);

    ssize_t bytes_read = pread(fd, buffer, (size_t)size, (off_t)offset);
    close(fd);

    if (bytes_read < 0) {
        free(buffer);
        return "";
    }

    buffer[bytes_read] = '\0';
    return buffer;
}

static inline const char* rt_file_text_at_string_data(int64_t value, int64_t* len_out) {
    return rt__shared_file_text_at_string_data(value, len_out);
}

SPL_RUNTIME_NATIVE_TWIN int64_t rt_file_write_text_at(int64_t path_value, int64_t offset, int64_t data_value) {
    int64_t path_len = 0;
    int64_t data_len = 0;
    const char* path = rt_file_text_at_string_data(path_value, &path_len);
    const char* data = rt_file_text_at_string_data(data_value, &data_len);
    (void)path_len;
    if (!path || !data || offset < 0 || data_len < 0) return -1;

    int64_t size = data_len;
    if (size == 0) return 0;

    /* Open or create file, preserve existing content */
    int fd = open(path, O_WRONLY | O_CREAT, 0644);
    if (fd < 0) return -1;

    ssize_t bytes_written = pwrite(fd, data, (size_t)size, (off_t)offset);
    close(fd);

    return (int64_t)bytes_written;
}

/* ----------------------------------------------------------------
 * Memory-Mapped File I/O
 * ---------------------------------------------------------------- */

SPL_RUNTIME_NATIVE_TWIN int64_t rt_mmap(int64_t path_value, int64_t size, int64_t offset, int64_t readonly) {
    /* Tagged-value `text` contract per runtime.h: rt_mmap is ABSENT from
     * text_arg_indices, so the caller passes ONE tagged value, not a C
     * string. The old `const char*` shape never matched a generated caller. */
    int64_t path_len = rt_string_len(path_value);
    const uint8_t* path_ptr = rt_string_data(path_value);
    if (!path_ptr || path_len <= 0 || path_len >= 4096 || size <= 0 || offset < 0) return 0;
    char path[4096];
    memcpy(path, path_ptr, (size_t)path_len);
    path[path_len] = 0;  /* NUL-terminate */
    /* Bounds contract shared with the Rust owner and runtime_native.c: the
     * region must lie inside the file, else a later access SIGBUSes. */
    uint64_t end = (uint64_t)offset + (uint64_t)size;
    if (end < (uint64_t)offset) return 0;

    int prot = readonly != 0 ? PROT_READ : (PROT_READ | PROT_WRITE);
    int flags = MAP_SHARED;
    int open_flags = readonly != 0 ? O_RDONLY : O_RDWR;

    int fd = open(path, open_flags);
    if (fd < 0) return 0;
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size < 0 || (uint64_t)st.st_size < end) {
        close(fd);
        return 0;
    }

    void* addr = mmap(NULL, (size_t)size, prot, flags, fd, (off_t)offset);
    close(fd);

    if (addr == MAP_FAILED) return 0;
    return (int64_t)(intptr_t)addr;
}

SPL_RUNTIME_NATIVE_TWIN bool rt_munmap(int64_t addr, int64_t size) {
    if (!addr || size <= 0) return false;
    return munmap((void*)(intptr_t)addr, (size_t)size) == 0;
}

SPL_RUNTIME_NATIVE_TWIN bool rt_madvise(int64_t addr, int64_t size, int64_t advice) {
    if (!addr || size <= 0) return false;

    /* Convert advice codes: 0=NORMAL, 1=RANDOM, 2=SEQUENTIAL, 3=WILLNEED, 4=DONTNEED */
    int posix_advice;
    switch (advice) {
        case 0: posix_advice = MADV_NORMAL; break;
        case 1: posix_advice = MADV_RANDOM; break;
        case 2: posix_advice = MADV_SEQUENTIAL; break;
        case 3: posix_advice = MADV_WILLNEED; break;
        case 4: posix_advice = MADV_DONTNEED; break;
        default: return false;
    }

    return madvise((void*)(intptr_t)addr, (size_t)size, posix_advice) == 0;
}

SPL_RUNTIME_NATIVE_TWIN bool rt_msync(int64_t addr, int64_t size) {
    if (!addr || size <= 0) return false;
    return msync((void*)(intptr_t)addr, (size_t)size, MS_SYNC) == 0;
}

/* ----------------------------------------------------------------
 * Raw mmap/mprotect Syscall Wrappers (address-based, for SMF loader)
 * ---------------------------------------------------------------- */

SPL_RUNTIME_NATIVE_TWIN int64_t rt_mmap_raw(int64_t addr, int64_t length, int64_t prot, int64_t flags, int64_t fd, int64_t offset) {
    if (length <= 0 || offset < 0) return -1;
    /* SFFI executable mappings must transition RW -> RX; never admit RWX. */
    if ((prot & (PROT_WRITE | PROT_EXEC)) == (PROT_WRITE | PROT_EXEC)) return -1;
    void* result = mmap((void*)(uintptr_t)addr, (size_t)length, (int)prot, (int)flags, (int)fd, (off_t)offset);
    if (result == MAP_FAILED) return -1;
    return (int64_t)(uintptr_t)result;
}

int64_t rt_munmap_raw(int64_t addr, int64_t length) {
    if (!addr || length <= 0) return -1;
    return (int64_t)munmap((void*)(uintptr_t)addr, (size_t)length);
}

static bool rt_sync_instruction_cache(int64_t addr, int64_t length) {
#if defined(__i386__) || defined(__x86_64__)
    (void)addr;
    (void)length;
    return true; /* Unified/coherent instruction and data caches. */
#elif defined(__GNUC__) || defined(__clang__)
    uintptr_t start = (uintptr_t)addr;
    if ((uint64_t)length > (uint64_t)(UINTPTR_MAX - start)) return false;
    __builtin___clear_cache((char*)start, (char*)(start + (uintptr_t)length));
    return true;
#else
    (void)addr;
    (void)length;
    return false;
#endif
}

int64_t rt_mprotect(int64_t addr, int64_t length, int64_t prot) {
    if (!addr || length <= 0) return -1;
    if ((prot & (PROT_WRITE | PROT_EXEC)) == (PROT_WRITE | PROT_EXEC)) return -1;
    if (mprotect((void*)(uintptr_t)addr, (size_t)length, (int)prot) != 0) return -1;
    if ((prot & PROT_EXEC) != 0 && !rt_sync_instruction_cache(addr, length)) {
        (void)mprotect((void*)(uintptr_t)addr, (size_t)length, PROT_NONE);
        return -1;
    }
    return 0;
}

int64_t rt_madvise_raw(int64_t addr, int64_t length, int64_t advice) {
    if (!addr || length <= 0) return -1;
    return (int64_t)madvise((void*)(uintptr_t)addr, (size_t)length, (int)advice);
}

int64_t rt_msync_flags(int64_t addr, int64_t length, int64_t flags) {
    if (!addr || length <= 0) return -1;
    return (int64_t)msync((void*)(uintptr_t)addr, (size_t)length, (int)flags);
}

int64_t rt_mlock(int64_t addr, int64_t length) {
    if (!addr || length <= 0) return -1;
    return (int64_t)mlock((void*)(uintptr_t)addr, (size_t)length);
}

int64_t rt_munlock(int64_t addr, int64_t length) {
    if (!addr || length <= 0) return -1;
    return (int64_t)munlock((void*)(uintptr_t)addr, (size_t)length);
}

SPL_RUNTIME_NATIVE_TWIN int64_t rt_open_fd(const char* path, int64_t flags, int64_t mode) {
    /* Tagged text or char*, like the runtime_native.c twin. */
    const uint8_t* text_bytes = rt_string_data((int64_t)(uintptr_t)path);
    if (text_bytes) path = (const char*)text_bytes;
    if (!path) return -1;
    return (int64_t)open(path, (int)flags, (mode_t)mode);
}

SPL_RUNTIME_NATIVE_TWIN int64_t rt_close_fd(int64_t fd) {
    if (fd < 0) return -1;
    return (int64_t)close((int)fd);
}

int64_t rt_page_size(void) {
    return (int64_t)sysconf(_SC_PAGESIZE);
}

/* ----------------------------------------------------------------
 * High-Resolution Time
 * ---------------------------------------------------------------- */

static bool rt_monotonic_time(struct timespec* ts) {
    if (!ts) return false;
#if defined(CLOCK_MONOTONIC_RAW)
    return clock_gettime(CLOCK_MONOTONIC_RAW, ts) == 0;
#elif defined(CLOCK_MONOTONIC)
    return clock_gettime(CLOCK_MONOTONIC, ts) == 0;
#else
    return clock_gettime(CLOCK_REALTIME, ts) == 0;
#endif
}

SPL_RUNTIME_NATIVE_TWIN int64_t rt_time_now_nanos(void) {
    struct timespec ts;
    if (!rt_monotonic_time(&ts)) {
        return -1;
    }
    if (ts.tv_sec < 0 || (int64_t)ts.tv_sec > INT64_MAX / 1000000000LL) return -1;
    if ((int64_t)ts.tv_sec == INT64_MAX / 1000000000LL &&
        ts.tv_nsec > INT64_MAX % 1000000000LL) return -1;
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

SPL_RUNTIME_NATIVE_TWIN int64_t rt_time_now_micros(void) {
    struct timespec ts;
    if (!rt_monotonic_time(&ts)) {
        return -1;
    }
    if (ts.tv_sec < 0 || (int64_t)ts.tv_sec > INT64_MAX / 1000000LL) return -1;
    if ((int64_t)ts.tv_sec == INT64_MAX / 1000000LL &&
        ts.tv_nsec / 1000 > INT64_MAX % 1000000LL) return -1;
    return (int64_t)ts.tv_sec * 1000000LL + (int64_t)ts.tv_nsec / 1000LL;
}

/* ----------------------------------------------------------------
 * Environment
 * ---------------------------------------------------------------- */

void spl_env_set(const char* key, const char* value) {
    if (!key) return;
    if (value) {
        setenv(key, value, 1);
    } else {
        unsetenv(key);
    }
}

/* ----------------------------------------------------------------
 * New Cross-Platform Functions
 * ---------------------------------------------------------------- */

char* rt_getcwd(void) {
    char buf[PATH_MAX];
    if (getcwd(buf, sizeof(buf))) {
        return rt_oom_strdup("text", buf);
    }
    return rt_oom_strdup("text", ".");
}

bool rt_is_dir(const char* path) {
    if (!path) return false;
    struct stat st;
    return stat(path, &st) == 0 && S_ISDIR(st.st_mode);
}

bool rt_rename(const char* src, const char* dst) {
    if (!src || !dst) return false;
    return rename(src, dst) == 0;
}

void rt_sleep_ms_native(int64_t ms) {
    if (ms <= 0) return;
    struct timespec req;
    req.tv_sec = ms / 1000;
    req.tv_nsec = (ms % 1000) * 1000000LL;
    nanosleep(&req, NULL);
}

int64_t rt_getpid(void) {
    return (int64_t)getpid();
}

char* rt_hostname(void) {
    char buf[256];
    if (gethostname(buf, sizeof(buf)) == 0) {
        buf[sizeof(buf) - 1] = '\0';
        return rt_oom_strdup("text", buf);
    }
    return rt_oom_strdup("text", "localhost");
}

int64_t rt_thread_available_parallelism(void) {
    long count = sysconf(_SC_NPROCESSORS_ONLN);
    return count > 0 ? (int64_t)count : 1;
}

SPL_RUNTIME_NATIVE_TWIN int64_t rt_time_now_unix_micros(void) {
    struct timeval tv;
    if (gettimeofday(&tv, NULL) == 0) {
        if (tv.tv_sec < 0 || (int64_t)tv.tv_sec > INT64_MAX / 1000000LL) return -1;
        if ((int64_t)tv.tv_sec == INT64_MAX / 1000000LL &&
            tv.tv_usec > INT64_MAX % 1000000LL) return -1;
        return (int64_t)tv.tv_sec * 1000000LL + (int64_t)tv.tv_usec;
    }
    return -1;
}

/* ----------------------------------------------------------------
 * Process Async
 * ---------------------------------------------------------------- */

/* The argument gate of both spawn functions, as in runtime_legacy_core.c. */
static bool rt_unix_spawn_args_ok(const char* cmd, const char** args, int64_t arg_count) {
    if (!cmd || !*cmd || arg_count < 0 || arg_count > 32768 || (arg_count > 0 && !args)) return false;
    for (int64_t i = 0; i < arg_count; i++) if (!args[i]) return false;
    return true;
}

int64_t rt_process_spawn_async(const char* cmd, const char** args, int64_t arg_count) {
    if (!rt_unix_spawn_args_ok(cmd, args, arg_count)) return -1;

#if defined(__APPLE__)
    /* Prepare argv in the parent. A multithreaded macOS runtime must not do
     * malloc/execvp work in a forked child before exec. */
    char** argv = (char**)calloc((size_t)arg_count + 2, sizeof(char*));
    if (!argv) return -1;
    argv[0] = (char*)cmd;
    for (int64_t i = 0; i < arg_count; i++) argv[i + 1] = (char*)args[i];
    pid_t pid = -1;
    int error = runtime_spawn_async_macos(&pid, cmd, argv);
    free(argv);
    return error == 0 ? (int64_t)pid : -1;
#else

    pid_t pid = fork();
    if (pid < 0) {
        return -1;  /* Fork failed */
    }

    if (pid == 0) {
        /* Child process */
        char** argv = (char**)malloc(sizeof(char*) * (arg_count + 2));
        if (!argv) _exit(1);

        argv[0] = (char*)cmd;
        for (int64_t i = 0; i < arg_count; i++) {
            argv[i + 1] = (char*)args[i];
        }
        argv[arg_count + 1] = NULL;

        execvp(cmd, argv);
        /* If execvp returns, it failed */
        _exit(127);
    }

    /* Parent process */
    return (int64_t)pid;
#endif
}

static void rt_guarded_stop_group(pid_t worker, bool worker_live) {
    if (worker <= 0) return;
    if (kill(-worker, SIGTERM) != 0 && (!worker_live || kill(worker, SIGTERM) != 0)) return;
    usleep(100000);
    (void)kill(-worker, SIGKILL);
    if (worker_live) (void)kill(worker, SIGKILL);
}

/* Supervise ordinary descendants; a child that deliberately calls setsid()
 * escapes this process-group ownership contract. */
int64_t rt_process_spawn_guarded(const char* cmd, const char** args, int64_t arg_count) {
    if (!rt_unix_spawn_args_ok(cmd, args, arg_count)) return -1;
    pid_t expected_parent = getpid();
    pid_t guardian = fork();
    if (guardian < 0) return -1;
    if (guardian != 0) return (int64_t)guardian;
    if (getppid() != expected_parent) _exit(143);

    pid_t worker = fork();
    if (worker < 0) _exit(127);
    if (worker == 0) {
        (void)setpgid(0, 0);
        char** argv = (char**)malloc(sizeof(char*) * ((size_t)arg_count + 2));
        if (!argv) _exit(1);
        argv[0] = (char*)cmd;
        for (int64_t i = 0; i < arg_count; i++) argv[i + 1] = (char*)args[i];
        argv[arg_count + 1] = NULL;
        execvp(cmd, argv);
        _exit(127);
    }
    (void)setpgid(worker, worker);

    for (;;) {
        int status = 0;
        pid_t waited = waitpid(worker, &status, WNOHANG);
        if (waited == worker) {
            rt_guarded_stop_group(worker, false);
            if (WIFEXITED(status)) _exit(WEXITSTATUS(status));
            if (WIFSIGNALED(status)) {
                int sig = WTERMSIG(status);
                (void)signal(sig, SIG_DFL);
                (void)kill(getpid(), sig);
            }
            _exit(127);
        }
        if (waited < 0 && errno != EINTR) {
            rt_guarded_stop_group(worker, true);
            _exit(127);
        }
        if (getppid() != expected_parent) {
            rt_guarded_stop_group(worker, true);
            while (waitpid(worker, NULL, 0) < 0 && errno == EINTR) {}
            _exit(143);
        }
        usleep(10000);
    }
}

static int64_t rt_unix_wait_status_to_code(int status) {
    if (WIFEXITED(status)) return (int64_t)WEXITSTATUS(status);
    /* Mirror runtime_process.c and env_process.rs: encode POSIX signal deaths
     * as -(128 + signo) instead of collapsing them onto the -1 wait sentinel. */
    if (WIFSIGNALED(status)) return (int64_t)(-(128 + WTERMSIG(status)));
    return -1;
}

/* SPL_RUNTIME_OWNER_TWIN: runtime_process.c's body also records the reaped
 * child's rusage for rt_process_last_child_peak_rss_kib; it must win wherever
 * both are linked.
 * A larger pid wraps as pid_t: 4294967295 becomes -1, and kill(-1) signals
 * every process of the user. The three functions below refuse it. */
SPL_RUNTIME_OWNER_TWIN int64_t rt_process_wait(int64_t pid, int64_t timeout_ms) {
    if (pid <= 0 || pid > INT32_MAX) return -1;

    int status = 0;
    if (timeout_ms <= 0) {
        /* No timeout - blocking wait (retry on EINTR) */
        pid_t waited;
        do {
            waited = waitpid((pid_t)pid, &status, 0);
        } while (waited < 0 && errno == EINTR);
        if (waited < 0) {
            return -1;
        }
        return rt_unix_wait_status_to_code(status);
    }

    /* With timeout - use WNOHANG and poll */
    int64_t elapsed_ms = 0;
    for (;;) {
        pid_t result = waitpid((pid_t)pid, &status, WNOHANG);
        if (result < 0 && errno == EINTR) continue;
        if (result < 0) {
            return -1;  /* Error */
        }
        if (result > 0) {
            /* Process exited */
            return rt_unix_wait_status_to_code(status);
        }
        if (elapsed_ms >= timeout_ms) {
            return -2;  /* Timeout */
        }
        /* Still running - sleep and retry */
        usleep(10000);  /* 10ms */
        elapsed_ms += 10;
    }
}

SPL_RUNTIME_NATIVE_TWIN bool rt_process_is_running(int64_t pid) {
    if (pid <= 0 || pid > INT32_MAX) return false;

    /* Try waitpid(WNOHANG) first: this correctly handles direct children.
     * - Returns 0: child still running.
     * - Returns pid: child has exited (zombie reaped); process is NOT running.
     * - Returns -1/ECHILD: pid is not our child — fall through to kill(pid,0).
     * This fixes the bug where a zombie child (exited but not yet reaped) was
     * reported as running because kill(pid,0) returns 0 for zombies. */
    int status;
    pid_t result = waitpid((pid_t)pid, &status, WNOHANG);
    if (result == (pid_t)pid) {
        /* Child exited; we just reaped it. */
        return false;
    }
    if (result == 0) {
        /* waitpid returned 0: child exists and has NOT exited yet. */
        return true;
    }
    /* result == -1: ECHILD means pid is not our child (async-spawned grandchild,
     * or pid was already reaped). Use kill(pid,0) as fallback:
     * - Returns 0 or -1/EPERM: process exists and is running.
     * - Returns -1/ESRCH: process does not exist. */
    if (kill((pid_t)pid, 0) == 0) {
        return true;
    }
    return (errno == EPERM);
}

SPL_RUNTIME_NATIVE_TWIN int64_t rt_process_start_identity(int64_t pid) {
    if (pid <= 0) return 0;
#if defined(__linux__)
    char path[64], line[2048];
    snprintf(path, sizeof(path), "/proc/%lld/stat", (long long)pid);
    FILE* file = fopen(path, "r");
    if (!file) return 0;
    if (!fgets(line, sizeof(line), file)) {
        fclose(file);
        return 0;
    }
    fclose(file);
    char* cursor = strrchr(line, ')');
    if (!cursor || cursor[1] != ' ') return 0;
    cursor += 2;
    for (int field = 3; field < 22; field++) {
        cursor = strchr(cursor, ' ');
        if (!cursor) return 0;
        cursor++;
    }
    errno = 0;
    char* end = NULL;
    unsigned long long value = strtoull(cursor, &end, 10);
    if (errno != 0 || end == cursor || value > INT64_MAX) return 0;
    return (int64_t)value;
#elif defined(__APPLE__)
    struct proc_bsdinfo info;
    int bytes = proc_pidinfo((int)pid, PROC_PIDTBSDINFO, 0, &info, sizeof(info));
    if (bytes != sizeof(info)) return 0;
    uint64_t seconds = (uint64_t)info.pbi_start_tvsec;
    uint64_t micros = (uint64_t)info.pbi_start_tvusec;
    if (seconds > (uint64_t)INT64_MAX / 1000000ULL) return 0;
    return (int64_t)(seconds * 1000000ULL + micros);
#else
    return 0;
#endif
}

SPL_RUNTIME_NATIVE_TWIN bool rt_process_kill(int64_t pid) {
    if (pid <= 0 || pid > INT32_MAX) return false;

    /* Send SIGTERM first */
    if (kill((pid_t)pid, SIGTERM) != 0) {
        return false;
    }

    /* Give it 100ms to terminate gracefully */
    usleep(100000);

    /* If still running, send SIGKILL */
    if (rt_process_is_running(pid)) {
        if (kill((pid_t)pid, SIGKILL) != 0) return false;

        /* Reap the child after the forced kill.  Leaving this wait to callers
         * leaks a zombie because the process has already reached a terminal
         * state by the time this function returns. */
        int status;
        while (waitpid((pid_t)pid, &status, 0) < 0) {
            if (errno == EINTR) continue;
            if (errno == ECHILD) break;
            return false;
        }
    }

    return true;
}

/* ----------------------------------------------------------------
 * QMP Unix-Socket Primitives (persistent connection for QMP protocol)
 * ---------------------------------------------------------------- */

#include <sys/socket.h>
#include <sys/un.h>

/* Connect to a Unix-domain stream socket. Returns fd >= 0 on success, -1 on error. */
int64_t rt_unix_socket_connect(const uint8_t* path_ptr, uint64_t path_len) {
    if (!path_ptr || path_len == 0) return -1;

    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    if (path_len >= sizeof(addr.sun_path) || memchr(path_ptr, '\0', (size_t)path_len) != NULL) {
        return -1;
    }

    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return -1;

    memcpy(addr.sun_path, path_ptr, (size_t)path_len);
    addr.sun_path[path_len] = '\0';

    if (connect(fd, (struct sockaddr*)&addr, sizeof(addr)) != 0) {
        close(fd);
        return -1;
    }
    return (int64_t)fd;
}

/* Write all of data to an open fd. Returns bytes written or -1. */
SPL_RUNTIME_NATIVE_TWIN int64_t rt_fd_write(int64_t fd, const char* data, int64_t len) {
    if (fd < 0 || !data || len < 0) return -1;
    ssize_t written = 0;
    while (written < (ssize_t)len) {
        ssize_t n = write((int)fd, data + written, (size_t)(len - written));
        if (n <= 0) return written > 0 ? (int64_t)written : -1;
        written += n;
    }
    return (int64_t)written;
}

/* Read up to max bytes from fd, stopping when stop_byte is seen or max reached.
 * Returns a null-terminated heap string (caller must treat as borrowed — runtime GC owns it).
 * Returns "" on error or EOF with no data. */
SPL_RUNTIME_NATIVE_TWIN const char* rt_fd_read_until(int64_t fd, uint8_t stop_byte, int64_t max) {
    if (fd < 0 || max <= 0) return "";

    char* buf = (char*)rt_oom_malloc("file read", (size_t)max + 1);

    int64_t total = 0;
    while (total < max) {
        ssize_t n = read((int)fd, buf + total, 1);
        if (n <= 0) break;  /* EOF or error */
        total++;
        if ((uint8_t)buf[total - 1] == stop_byte) break;
    }
    buf[total] = '\0';
    return buf;  /* leaked intentionally — matches runtime text ownership model */
}

/* Close an fd. Returns true on success. */
SPL_RUNTIME_NATIVE_TWIN bool rt_fd_close(int64_t fd) {
    if (fd < 0) return false;
    return close((int)fd) == 0;
}

#endif /* SPL_UNIX_COMMON_H */
