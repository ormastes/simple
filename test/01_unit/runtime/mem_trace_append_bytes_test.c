/* rt_mem_trace_append_bytes: binary-safe, written-through (no fsync) append to a
 * claimed trace fd (Spy phase markers). Unlike rt_mem_snapshot_append_flush it
 * must accept NUL bytes and records that do not end in a newline.
 *
 * Run: sh scripts/check/check-runtime-mem-trace-append.shs (CC=clang, never GCC)
 * Manual: clang -std=gnu11 -ffunction-sections -I src/runtime <this file>
 *   src/runtime/runtime_legacy_core.c -Wl,--gc-sections -o t, then: t <scratch-dir>
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int64_t rt_heap_live_bytes(void) { return 1; }
int64_t rt_heap_peak_bytes(void) { return 2; }
int64_t rt_time_now_monotonic_ms(void) { return 3; }
extern int64_t rt_mem_snapshot_open(const char* path, int64_t path_len);
extern int rt_mem_snapshot_close(int64_t fd);
extern int rt_mem_trace_append_bytes(int64_t fd, const uint8_t* data, int64_t len);
#if defined(_WIN32)
/* COFF lld keeps unrelated runtime_legacy_core.c references; ELF --gc-sections drops them. */
void rt_array_new(void) {}
void rt_string_new(void) {}
void rt_array_push(void) {}
void rt_process_spawn_async_owned_windows(void) {}
void rt_text_slice_audit_level(void) {}
void rt_text_slice_audit_note(void) {}
void rt_value_bool(void) {}
#endif

#define CHECK(c, rc) do { if (!(c)) { fprintf(stderr, "FAIL line %d: %s\n", __LINE__, #c); return rc; } ++checks; } while (0)

int main(int argc, char** argv) {
    int checks = 0;
    if (argc != 2) return 90;
    char path[1024];
    snprintf(path, sizeof(path), "%s/trace.bin", argv[1]);
    int64_t fd = rt_mem_snapshot_open(path, (int64_t)strlen(path));
    CHECK(fd >= 0 && fd != 0, 1);

    unsigned char a[96], b[96];
    for (int i = 0; i < 96; i++) { a[i] = (unsigned char)i; b[i] = (unsigned char)(255 - i); }
    a[10] = 0; a[95] = 0; b[0] = '\n'; b[95] = 0;     /* NULs and no trailing newline */
    CHECK(rt_mem_trace_append_bytes(fd, a, 96) == 1, 2);
    CHECK(rt_mem_trace_append_bytes(fd, b, 96) == 1, 3);
    /* rejects: empty, null data, bad fd */
    CHECK(rt_mem_trace_append_bytes(fd, a, 0) == 0, 4);
    CHECK(rt_mem_trace_append_bytes(fd, NULL, 4) == 0, 5);
    CHECK(rt_mem_trace_append_bytes(-1, a, 96) == 0, 6);
    CHECK(rt_mem_snapshot_close(fd) == 1, 7);

    FILE* f = fopen(path, "rb");
    CHECK(f != NULL, 8);
    unsigned char got[300];
    size_t n = fread(got, 1, sizeof(got), f);
    fclose(f);
    CHECK(n == 192, 9);
    CHECK(memcmp(got, a, 96) == 0, 10);
    CHECK(memcmp(got + 96, b, 96) == 0, 11);
    printf("MEM_TRACE_APPEND_PASS checks=%d\n", checks);
    return 0;
}
