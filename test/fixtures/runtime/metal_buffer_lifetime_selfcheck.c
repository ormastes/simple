/* rt_metal_free_buffer must release the memory of a buffer that was uploaded to
 * or downloaded from, also when the caller never drains an autorelease pool.
 *   sh scripts/build/build_spl_metal.shs
 *   clang test/fixtures/runtime/metal_buffer_lifetime_selfcheck.c build/sffi/libspl_metal.dylib \
 *     -framework Metal -framework Foundation -lobjc -Wl,-rpath,build/sffi -o build/metal_buffer_lifetime
 *   build/metal_buffer_lifetime */
#include <objc/message.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int64_t rt_metal_init(void);
int64_t rt_metal_create_device(int64_t);
int64_t rt_metal_alloc_buffer(int64_t, int64_t);
int64_t rt_metal_free_buffer(int64_t);
int64_t rt_metal_buffer_upload_raw(int64_t, int64_t, int64_t);
int64_t rt_metal_buffer_download_raw(int64_t, int64_t, int64_t);
id MTLCreateSystemDefaultDevice(void);

#define MB (1024 * 1024)

int main(void) {
    rt_metal_init();
    int64_t dev = rt_metal_create_device(0);
    id device = MTLCreateSystemDefaultDevice();
    char *host = calloc(1, MB);
    if (!dev || !device || !host) { fprintf(stderr, "ERROR: no Metal device, nothing was checked\n"); return 2; }
    unsigned long (*used)(id, SEL) = (unsigned long (*)(id, SEL))objc_msgSend;
    SEL allocated = sel_registerName("currentAllocatedSize");
    unsigned long before = used(device, allocated);
    for (int i = 0; i < 200; i++) {
        int64_t buf = rt_metal_alloc_buffer(dev, MB);
        if (!buf || !rt_metal_buffer_upload_raw(buf, (int64_t)(uintptr_t)host, MB) ||
            !rt_metal_buffer_download_raw((int64_t)(uintptr_t)host, buf, MB) || !rt_metal_free_buffer(buf)) {
            fprintf(stderr, "FAIL: buffer call %d\n", i); return 1;
        }
    }
    long kept = ((long)used(device, allocated) - (long)before) / MB;
    printf("%s: %ld MB of 200 MB still allocated\n", kept < 20 ? "PASS" : "FAIL", kept);
    return kept < 20 ? 0 : 1;
}
