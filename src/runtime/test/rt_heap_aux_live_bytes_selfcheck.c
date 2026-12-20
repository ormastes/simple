/* Self-check for rt_heap_aux_live_bytes / rt_heap_array_capacity_bytes in
 * runtime_native.c: container backing-buffer accounting (array element
 * buffers + dict entry tables). Allocating aux memory must raise the counter,
 * growing must raise it further, and freeing must return it to the baseline.
 *
 * Build + run (clang + lld only; Windows = llvm-mingw UCRT):
 *   clang -std=gnu11 -O1 -fuse-ld=lld -o build/rt_aux \
 *      src/runtime/test/rt_heap_aux_live_bytes_selfcheck.c \
 *      <core-C runtime archive: runtime_core_c_sources_v1 objects> && build/rt_aux
 */
#include <stdint.h>
#include <stdio.h>
#if defined(_WIN32)
#include <fcntl.h>
#include <io.h>
#include <process.h>
#include <windows.h>
#else
#include <unistd.h>
#endif

#include "../runtime.h"

extern int64_t rt_heap_aux_live_bytes(void);
extern int64_t rt_heap_array_capacity_bytes(void);
extern int64_t rt_io_file_read_all(int64_t fd);
extern int64_t rt_dict_new(int64_t cap_hint);
extern int8_t rt_dict_set(int64_t dict, int64_t key, int64_t value);
extern int64_t rt_dict_free_deep(int64_t dict);

static int failures = 0;

static void check(int cond, const char* what) {
    printf("  %s %s\n", cond ? "ok  " : "FAIL", what);
    if (!cond) failures++;
}

static void check_file_read_scope(void) {
    const uint8_t payload[8193] = {0x81, [8192] = 0xfe};
    const int64_t length = sizeof(payload);
#if defined(_WIN32)
    long pid = _getpid();
#else
    long pid = getpid();
#endif
    char path[80];
    snprintf(path, sizeof(path), "rt-aux-read-%ld.tmp", pid);
    FILE* file = fopen(path, "w+bx");
    check(file != NULL, "opened read fixture");
    if (!file) return;
    int ready = fwrite(payload, 1, sizeof(payload), file) == sizeof(payload) &&
        fflush(file) == 0 && fseek(file, 0, SEEK_SET) == 0;
    check(ready, "wrote read fixture");
    int64_t base_aux = rt_heap_aux_live_bytes();
    int64_t base_cap = rt_heap_array_capacity_bytes();
    int8_t scoped = ready && rt_transient_array_scope_begin();
    check(scoped, "entered scope for file array");
    if (scoped) {
#if defined(_WIN32)
        int fd = _fileno(file);
#else
        int fd = fileno(file);
#endif
        int64_t result = rt_io_file_read_all(fd);
        SplArray* bytes = (SplArray*)(uintptr_t)result;
        check(rt_array_len_safe(result) == length &&
              rt_array_get(bytes, 0) == 0x81 && rt_array_get(bytes, length - 1) == 0xfe,
              "whole-file read returns the packed data");
        check(rt_heap_aux_live_bytes() - base_aux == length &&
              rt_heap_array_capacity_bytes() - base_cap == length,
              "whole-file read accounts for the visible capacity");
        check(rt_transient_array_scope_end(), "ended scope for file array");
        check(rt_heap_aux_live_bytes() == base_aux && rt_heap_array_capacity_bytes() == base_cap,
              "scope teardown releases file array accounting");
    }
    check(fclose(file) == 0, "closed read fixture");
    check(remove(path) == 0, "removed read fixture");
}

#if defined(_WIN32)
static void check_text_read_offset(void) {
    const uint8_t data[20000] = {[8200] = 26};
    char path[80];
    snprintf(path, sizeof(path), "rt-aux-text-%ld.tmp", (long)_getpid());
    FILE* file = fopen(path, "w+bx");
    check(file != NULL, "opened text-mode fixture");
    if (!file) return;
    int ready = fwrite(data, 1, sizeof(data), file) == sizeof(data);
    int closed = fclose(file) == 0;
    check(ready && closed, "wrote text-mode fixture");
    if (ready && closed) {
        int fd = _open(path, _O_RDONLY | _O_TEXT);
        check(fd >= 0, "opened text descriptor");
        if (fd >= 0) {
            int64_t result = rt_io_file_read_all(fd);
            check(rt_array_len_safe(result) == 8200, "text read stopped at Ctrl-Z");
            LARGE_INTEGER zero = {0};
            LARGE_INTEGER position;
            check(SetFilePointerEx((HANDLE)_get_osfhandle(fd), zero, &position, FILE_CURRENT) &&
                  position.QuadPart == 16384, "text read retained the CRT file offset");
            rt_array_free((SplArray*)(uintptr_t)result);
            check(_close(fd) == 0, "closed text descriptor");
        }
    }
    check(remove(path) == 0, "removed text-mode fixture");
}
#endif

int main(void) {
    printf("rt_heap_aux_live_bytes selfcheck\n");
    int64_t base_aux = rt_heap_aux_live_bytes();
    int64_t base_cap = rt_heap_array_capacity_bytes();
    check(base_aux >= 0, "baseline aux bytes non-negative");
    check(base_cap >= 0 && base_cap <= base_aux, "array capacity is a subset of aux");

    /* 1. A fresh array allocates a backing buffer (min cap 4 x i64). */
    SplArray* a = rt_array_new(0);
    check(a != NULL, "array allocated");
    int64_t after_new = rt_heap_aux_live_bytes();
    check(after_new >= base_aux + 4 * (int64_t)sizeof(int64_t), "array create raises aux by >= 32 bytes");
    check(rt_heap_array_capacity_bytes() - base_cap == after_new - base_aux,
          "array create raises capacity bytes by the same amount");

    /* 2. Growth (realloc) raises it further. */
    for (int64_t i = 0; i < 1000; i++) rt_array_push(a, i);
    int64_t after_grow = rt_heap_aux_live_bytes();
    check(after_grow >= base_aux + 1000 * (int64_t)sizeof(int64_t), "push x1000 raises aux to >= 8000 bytes");
    check(after_grow > after_new, "growth strictly increases aux");

    /* 3. Free returns array bytes to the baseline. */
    rt_array_free(a);
    check(rt_heap_aux_live_bytes() == base_aux, "array free restores aux baseline");
    check(rt_heap_array_capacity_bytes() == base_cap, "array free restores capacity baseline");

    /* 4. Dict entry tables are aux bytes but not array capacity. */
    int64_t d = rt_dict_new(0);
    check(d != 0, "dict allocated");
    int64_t after_dict = rt_heap_aux_live_bytes();
    check(after_dict > base_aux, "dict create raises aux");
    check(rt_heap_array_capacity_bytes() == base_cap, "dict create leaves array capacity alone");
    for (int64_t i = 0; i < 200; i++) rt_dict_set(d, (i + 1) << 3, i << 3); /* tagged ints */
    check(rt_heap_aux_live_bytes() > after_dict, "dict resize raises aux");
    rt_dict_free_deep(d);
    check(rt_heap_aux_live_bytes() == base_aux, "dict free restores aux baseline");

    check_file_read_scope();
#if defined(_WIN32)
    check_text_read_offset();
#endif

    printf("%s (%d failures)\n", failures ? "FAIL" : "PASS", failures);
    return failures ? 1 : 0;
}
