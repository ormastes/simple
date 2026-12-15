/*
 * Build (clang only, never GCC; runtime_native.o + runtime_memory.o as in
 * src/runtime/test/rt_bootstrap_c_lane_simd_iofile_selfcheck.c):
 *   clang -c -std=gnu11 -ffunction-sections -DSIMPLE_CORE_C_STANDALONE=1 \
 *      -DSIMPLE_RUNTIME_MEMORY_OWNER=1 -DSIMPLE_RUNTIME_PROCESS_OWNED_STRING_FREE=1 \
 *      -Isrc/runtime -Isrc/runtime/platform -D_GNU_SOURCE \
 *      src/runtime/runtime_native.c -o rn.o
 *   clang -c -std=gnu11 -ffunction-sections -DSIMPLE_CORE_C_STANDALONE=1 \
 *      -DSIMPLE_RUNTIME_MEMORY_OWNER=1 -Isrc/runtime -Isrc/runtime/platform \
 *      src/runtime/runtime_memory.c -o runtime_memory.o
 *   clang -std=gnu11 -Wl,--gc-sections \
 *      test/01_unit/runtime/runtime_native_io_file_open_selfcheck.c \
 *      rn.o runtime_memory.o -lpthread -lm -ldl -o selfcheck && ./selfcheck
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* runtime_native.o alone does not define spl_panic (the archive takes it from
 * runtime.c); rt_io_file_* contract violations reference it since
 * 2026-12-09's raise decision. Same observable contract: print, abort. */
void spl_panic(const char* msg) {
    fprintf(stderr, "PANIC: %s\n", msg ? msg : "");
    abort();
}

int64_t rt_io_file_open(const uint8_t *path_ptr, uint64_t path_len, int64_t mode);
_Bool rt_io_file_close(int64_t fd);
int64_t rt_io_file_read_all(int64_t fd);
int64_t rt_array_len(void *array);
int64_t rt_bytes_u8_at(void *array, int64_t index);

int main(void) {
    char path[256];
    const char payload[] = "simple-io-abi";
    char actual[sizeof(payload)] = {0};
    int fd;

    snprintf(path, sizeof(path), "/tmp/simple-io-open-%ld.tmp", (long)getpid());
    unlink(path);

    fd = (int)rt_io_file_open((const uint8_t *)path, strlen(path), 1);
    if (fd < 0 || write(fd, payload, sizeof(payload)) != (ssize_t)sizeof(payload)) return 1;
    if (!rt_io_file_close(fd)) return 2;

    fd = (int)rt_io_file_open((const uint8_t *)path, strlen(path), 0);
    if (fd < 0) return 3;
    int64_t bytes = rt_io_file_read_all(fd);
    if (rt_array_len((void *)(uintptr_t)bytes) != (int64_t)sizeof(payload)) return 4;
    for (size_t i = 0; i < sizeof(payload); i++) {
        actual[i] = (char)rt_bytes_u8_at((void *)(uintptr_t)bytes, (int64_t)i);
    }
    if (!rt_io_file_close(fd) || memcmp(actual, payload, sizeof(payload)) != 0) return 5;

    unlink(path);
    if (rt_io_file_open((const uint8_t *)path, strlen(path), 0) != -1) return 6;
    if (rt_io_file_open(NULL, 1, 0) != -1) return 8;
    /* A bad open mode and a negative fd are contract violations that raise
     * (owner decision 2026-12-09); pinned in
     * src/runtime/test/rt_io_file_contract_raise_selfcheck.c. */
    return 0;
}
