/*
 * rt_io_file_* contract violations RAISE (owner decision 2026-12-09,
 * bug native_c_runtime_io_file_contract_sentinel_vs_raise_2026-12-09).
 *
 * A bad open mode, a negative fd, a bad seek whence, a negative SEEK_SET
 * offset or a negative read size is a caller bug, not an OS failure. The seed
 * interpreter (interpreter_extern/io_file.rs) and the self-hosted interpreter
 * (interpreter_run_abi.spl) raise for these; the C runtime has no catchable
 * raise, so it panics (spl_panic) with the seed's message text. Each case runs
 * in a forked child; the child must die with a non-zero status and print the
 * seed text on stderr. A child that returns a sentinel exits 0 -> FAIL.
 * Genuine OS failures (ENOENT) must keep their -1 / NIL results.
 *
 * Build (clang only; same TUs as the core-C bootstrap archive):
 *   . scripts/setup/llvm-toolchain-env.shs
 *   clang -c -std=gnu11 -ffunction-sections -DSIMPLE_CORE_C_STANDALONE=1 \
 *      -DSIMPLE_RUNTIME_MEMORY_OWNER=1 -DSIMPLE_RUNTIME_PROCESS_OWNED_STRING_FREE=1 \
 *      -Isrc/runtime -Isrc/runtime/platform -D_GNU_SOURCE \
 *      src/runtime/runtime_native.c -o rn.o
 *   clang -c -std=gnu11 -ffunction-sections -Isrc/runtime -D_GNU_SOURCE \
 *      src/runtime/runtime_simd_dispatch.c -o rsd.o
 *   clang -std=gnu11 -fuse-ld=lld -Wl,--gc-sections \
 *      src/runtime/test/rt_io_file_contract_raise_selfcheck.c \
 *      rn.o rsd.o -lpthread -lm -ldl -o selfcheck && ./selfcheck
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern int64_t rt_io_file_open(const uint8_t* path_ptr, uint64_t path_len, int64_t mode);
extern bool rt_io_file_close(int64_t fd);
extern int64_t rt_io_file_read(int64_t fd, int64_t size);
extern int64_t rt_io_file_read_all(int64_t fd);
extern int64_t rt_io_file_read_all_binary(int64_t fd);
extern int64_t rt_io_file_seek(int64_t fd, int64_t offset, int64_t whence);

/* The core-C archive takes spl_panic from runtime.c (prints "PANIC: <msg>",
 * writes a crash log, aborts); runtime_native.o alone does not define it, so
 * this selfcheck supplies the same observable contract, as the sibling
 * rt_*_selfcheck.c files do. */
void spl_panic(const char* msg) {
    fprintf(stderr, "PANIC: %s\n", msg ? msg : "");
    abort();
}

static char g_path[256];
static int g_fails = 0;

enum { C_OPEN_MODE, C_SEEK_FD, C_SEEK_WHENCE, C_SEEK_NEG_SET, C_READ_FD,
       C_READ_SIZE, C_READ_ALL_FD, C_READ_ALL_BIN_FD, C_CLOSE_FD };

static void run_case(int which) {
    int64_t fd = rt_io_file_open((const uint8_t*)g_path, strlen(g_path), 0);
    switch (which) {
        case C_OPEN_MODE: (void)rt_io_file_open((const uint8_t*)g_path, strlen(g_path), 99); break;
        case C_SEEK_FD: (void)rt_io_file_seek(-1, 0, 0); break;
        case C_SEEK_WHENCE: (void)rt_io_file_seek(fd, 0, 7); break;
        case C_SEEK_NEG_SET: (void)rt_io_file_seek(fd, -5, 0); break;
        case C_READ_FD: (void)rt_io_file_read(-1, 4); break;
        case C_READ_SIZE: (void)rt_io_file_read(fd, -3); break;
        case C_READ_ALL_FD: (void)rt_io_file_read_all(-1); break;
        case C_READ_ALL_BIN_FD: (void)rt_io_file_read_all_binary(-1); break;
        case C_CLOSE_FD: (void)rt_io_file_close(-1); break;
    }
}

static void expect_raise(int which, const char* name, const char* needle) {
    int pipefd[2];
    if (pipe(pipefd) != 0) { perror("pipe"); exit(2); }
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); exit(2); }
    if (pid == 0) {
        close(pipefd[0]);
        dup2(pipefd[1], 2);
        run_case(which);
        _exit(0); /* sentinel returned: no raise */
    }
    close(pipefd[1]);
    char buf[4096];
    size_t got = 0;
    ssize_t n;
    while (got < sizeof(buf) - 1 && (n = read(pipefd[0], buf + got, sizeof(buf) - 1 - got)) > 0)
        got += (size_t)n;
    buf[got] = '\0';
    close(pipefd[0]);
    int status = 0;
    waitpid(pid, &status, 0);
    bool died = !(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    bool text = strstr(buf, needle) != NULL;
    if (died && text) {
        printf("PASS %s raises: %s\n", name, needle);
    } else {
        printf("FAIL %s: died=%d text=%d (stderr: %.200s)\n", name, died, text, buf);
        g_fails++;
    }
}

int main(void) {
    char logdir[] = "/tmp/rt_io_contract_XXXXXX";
    if (!mkdtemp(logdir)) { perror("mkdtemp"); return 2; }
    setenv("SIMPLE_LOG_DIR", logdir, 1);
    snprintf(g_path, sizeof(g_path), "%s/data.bin", logdir);
    FILE* f = fopen(g_path, "wb");
    if (!f) return 2;
    fputs("0123456789", f);
    fclose(f);

    expect_raise(C_OPEN_MODE, "open bad mode", "rt_io_file_open: invalid mode 99");
    expect_raise(C_SEEK_FD, "seek negative fd", "rt_io_file_seek: argument 0 must be a valid file descriptor");
    expect_raise(C_SEEK_WHENCE, "seek bad whence", "rt_io_file_seek: invalid whence 7");
    expect_raise(C_SEEK_NEG_SET, "seek negative SEEK_SET", "rt_io_file_seek: negative SEEK_SET offset");
    expect_raise(C_READ_FD, "read negative fd", "rt_io_file_read: argument 0 must be a valid file descriptor");
    expect_raise(C_READ_SIZE, "read negative size", "rt_io_file_read: size must be non-negative, got -3");
    expect_raise(C_READ_ALL_FD, "read_all negative fd", "rt_io_file_read_all: argument 0 must be a valid file descriptor");
    expect_raise(C_READ_ALL_BIN_FD, "read_all_binary negative fd", "rt_io_file_read_all: argument 0 must be a valid file descriptor");
    expect_raise(C_CLOSE_FD, "close negative fd", "rt_io_file_close: argument 0 must be a valid file descriptor");

    /* OS failures are not contract violations: results unchanged, no raise. */
    char missing[300];
    snprintf(missing, sizeof(missing), "%s/missing.bin", logdir);
    if (rt_io_file_open((const uint8_t*)missing, strlen(missing), 0) != -1) {
        printf("FAIL open ENOENT no longer -1\n"); g_fails++;
    } else printf("PASS open ENOENT -> -1\n");
    int64_t fd = rt_io_file_open((const uint8_t*)g_path, strlen(g_path), 0);
    if (fd < 0 || rt_io_file_seek(fd, -1, 2) != 9 || rt_io_file_seek(fd, -20, 1) != -1) {
        printf("FAIL valid seek / OS-rejected SEEK_CUR changed\n"); g_fails++;
    } else printf("PASS SEEK_END -1 -> 9, SEEK_CUR before 0 -> -1\n");
    if (fd < 0 || !rt_io_file_close(fd)) { printf("FAIL close\n"); g_fails++; }
    if (rt_io_file_seek(fd, 0, 0) != -1) { printf("FAIL seek closed fd != -1\n"); g_fails++; }
    else printf("PASS seek on closed fd (EBADF) -> -1\n");

    char cmd[400];
    snprintf(cmd, sizeof(cmd), "rm -rf '%s'", logdir);
    if (system(cmd) != 0) { /* best-effort cleanup */ }
    if (g_fails) { printf("FAIL - %d case(s)\n", g_fails); return 1; }
    printf("PASS - all rt_io_file contract cases raise\n");
    return 0;
}
