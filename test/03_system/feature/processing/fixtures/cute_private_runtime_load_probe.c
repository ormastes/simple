#define _GNU_SOURCE
#include "simple_cutlass_aot_relu_v1.h"
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    const char *alternate = getenv("SIMPLE_TEST_RESIDENT_LIB");
    if (!alternate || !dlopen(alternate, RTLD_NOW | RTLD_NOLOAD)) return 2;
    void *image = dlopen(argv[1], RTLD_LOCAL | RTLD_NOW);
    if (!image) { fprintf(stderr, "%s\n", dlerror()); return 3; }
    int32_t (*inspect)(const SimpleCutlassGemmV1 *, SimpleCutlassGemmResultV1 *);
    int32_t (*submit)(const SimpleCutlassGemmV1 *, const SimpleCutlassSubmitV1 *, SimpleCutlassGemmResultV1 *);
    const char *names[2][2] = {
        {"rt_tile_aot_gemm_inspect_v1", "rt_tile_aot_gemm_submit_v1"},
        {"rt_tile_aot_gemm_relu_inspect_v1", "rt_tile_aot_gemm_relu_submit_v1"}
    };
    for (int mode = 0; mode < 2; ++mode) {
        void *inspect_ptr = dlvsym(image, names[mode][0], "SIMPLE_TILE_AOT_1.0");
        void *submit_ptr = dlvsym(image, names[mode][1], "SIMPLE_TILE_AOT_1.0");
        if (!inspect_ptr || !submit_ptr) return 4;
        memcpy(&inspect, &inspect_ptr, sizeof(inspect));
        memcpy(&submit, &submit_ptr, sizeof(submit));
        SimpleCutlassGemmV1 request = {
            sizeof(request), 1, 5, 3, 1, 0, 0x10000, 0x20000, 0x30000, 10, 6, 60
        };
        SimpleCutlassGemmResultV1 result = { sizeof(result), 1, 0, 0, 0, 0, 0 };
        SimpleCutlassSubmitV1 inputs = { sizeof(inputs), 1, 0, 0, 0, 0 };
        if (inspect(&request, &result) != SIMPLE_CUTLASS_OK || result.workspace_bytes != 0) return 5;
        --request.m;
        if (submit(&request, &inputs, &result) != SIMPLE_CUTLASS_BAD_DESCRIPTOR ||
            result.phase != SIMPLE_CUTLASS_PRE_SUBMISSION) return 6;
    }
    return dlclose(image) == 0 ? 0 : 7;
}
