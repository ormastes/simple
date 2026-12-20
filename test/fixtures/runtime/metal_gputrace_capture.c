/* TODO 292: produce a real Xcode .gputrace via libspl_metal programmatic capture.
 * Run with MTL_CAPTURE_ENABLED=1: metal_gputrace_capture <out.gputrace> */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

int64_t rt_metal_init(void);
int64_t rt_metal_create_device(int64_t);
int64_t rt_metal_compile_shader_raw(int64_t, int64_t, int64_t);
int64_t rt_metal_create_compute_pipeline_raw(int64_t, int64_t, int64_t, int64_t);
int64_t rt_metal_alloc_buffer(int64_t, int64_t);
int64_t rt_metal_buffer_download_raw(int64_t, int64_t, int64_t);
int64_t rt_metal_create_command_queue(int64_t);
int64_t rt_metal_create_command_buffer(int64_t);
int64_t rt_metal_commit_command_buffer(int64_t);
int64_t rt_metal_wait_completed(int64_t);
int64_t spl_metal_capture_begin_raw(int64_t, int64_t, int64_t);
int64_t spl_metal_capture_end(void);

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: %s <out.gputrace>\n", argv[0]); return 2; }
    rt_metal_init();
    int64_t dev = rt_metal_create_device(0);
    if (!dev) { fprintf(stderr, "FAIL: no Metal device\n"); return 1; }
    if (!spl_metal_capture_begin_raw(dev, (int64_t)(uintptr_t)argv[1], (int64_t)strlen(argv[1]))) {
        fprintf(stderr, "FAIL: capture begin\n"); return 1;
    }
    int64_t q = rt_metal_create_command_queue(dev);
    int64_t buf = rt_metal_alloc_buffer(dev, 256);
    int64_t cmd = rt_metal_create_command_buffer(q);
    if (!q || !buf || !cmd) { fprintf(stderr, "FAIL: queue/buffer/cmd\n"); return 1; }
    rt_metal_commit_command_buffer(cmd);
    rt_metal_wait_completed(cmd);
    if (!spl_metal_capture_end()) { fprintf(stderr, "FAIL: capture end\n"); return 1; }
    printf("PASS metal_gputrace_capture %s\n", argv[1]);
    return 0;
}
