/* Selfcheck for SIMPLE_MEMORY_LIMIT_MB enforcement in runtime_native.c
 * (__simple_runtime_init / rt_alloc / background RSS watchdog).
 * Run by test/01_unit/runtime/runtime_memory_limit_spec.spl. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

void __simple_runtime_init(void);
void __simple_runtime_shutdown(void);
void* rt_alloc(int64_t size);

static void touch_pages(unsigned char* p, size_t bytes) {
    for (size_t i = 0; i < bytes; i += 4096) {
        p[i] = (unsigned char)(i & 0xff);
    }
}

int main(int argc, char** argv) {
    const char* mode = argc > 1 ? argv[1] : "noop";
    __simple_runtime_init();
    if (strcmp(mode, "rt_alloc_burst") == 0) {
        /* Allocate and fault 48 MiB via rt_alloc in 4 MiB chunks. */
        for (int i = 0; i < 12; i++) {
            unsigned char* p = (unsigned char*)rt_alloc(4 * 1024 * 1024);
            if (p) touch_pages(p, 4 * 1024 * 1024);
        }
        /* Give the watchdog a brief window if pages faulted right at the end. */
        usleep(200000);
    } else if (strcmp(mode, "malloc_watchdog") == 0) {
        /* Allocate and fault 48 MiB via raw malloc (bypassing rt_alloc) so
         * the background RSS watchdog thread must catch it. */
        size_t sz = 48ULL * 1024ULL * 1024ULL;
        unsigned char* p = (unsigned char*)malloc(sz);
        if (p) touch_pages(p, sz);
        usleep(500000);
    }
    __simple_runtime_shutdown();
    return 0;
}
