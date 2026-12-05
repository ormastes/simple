#define _GNU_SOURCE
#include "simple_cutlass_aot_relu_v1.h"

#include <dlfcn.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

typedef int32_t (*inspect_fn)(const SimpleCutlassGemmV1 *, SimpleCutlassGemmResultV1 *);
typedef int32_t (*submit_fn)(const SimpleCutlassGemmV1 *, const SimpleCutlassSubmitV1 *, SimpleCutlassGemmResultV1 *);

_Static_assert(sizeof(SimpleCutlassGemmV1) == 72, "descriptor size");
_Static_assert(sizeof(SimpleCutlassSubmitV1) == 40, "submit size");
_Static_assert(sizeof(SimpleCutlassGemmResultV1) == 32, "result size");
_Static_assert(offsetof(SimpleCutlassGemmV1, reserved) == 20, "reserved word");
_Static_assert(_Generic(&rt_tile_aot_gemm_inspect_v1, inspect_fn: 1, default: 0), "plain inspect ABI");
_Static_assert(_Generic(&rt_tile_aot_gemm_submit_v1, submit_fn: 1, default: 0), "plain submit ABI");
_Static_assert(_Generic(&rt_tile_aot_gemm_relu_inspect_v1, inspect_fn: 1, default: 0), "relu inspect ABI");
_Static_assert(_Generic(&rt_tile_aot_gemm_relu_submit_v1, submit_fn: 1, default: 0), "relu submit ABI");

#define REQUIRE(expr) do { \
    if (!(expr)) { fprintf(stderr, "FAIL line %d: %s\n", __LINE__, #expr); return 1; } \
} while (0)

static int check_mode(void *image, const char *inspect_export, const char *submit_export) {
    void *inspect_symbol = dlvsym(image, inspect_export, "SIMPLE_TILE_AOT_1.0");
    void *submit_symbol = dlvsym(image, submit_export, "SIMPLE_TILE_AOT_1.0");
    REQUIRE(inspect_symbol && submit_symbol);
    inspect_fn inspect;
    submit_fn submit;
    memcpy(&inspect, &inspect_symbol, sizeof(inspect));
    memcpy(&submit, &submit_symbol, sizeof(submit));

    SimpleCutlassGemmV1 gemm = {
        .struct_size = sizeof(gemm), .abi_version = 1,
        .m = 3, .n = 1, .k = 1,
        .a_address = 0x10000, .b_address = 0x20000, .d_address = 0x30000,
        .a_capacity_bytes = 6, .b_capacity_bytes = 2, .d_capacity_bytes = 12,
    };
    SimpleCutlassGemmResultV1 result = {
        .struct_size = sizeof(result), .abi_version = 1,
    };
    SimpleCutlassSubmitV1 request = {
        .struct_size = sizeof(request), .abi_version = 1,
    };

    // Fake addresses test inspect only. Invalid submits fail before CUDA context lookup.
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_OK);
    REQUIRE(result.status == SIMPLE_CUTLASS_OK && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
    REQUIRE(result.workspace_bytes == 0);
    gemm.reserved = 1;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    REQUIRE(submit(&gemm, &request, &result) == SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    REQUIRE(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
    gemm.reserved = 0;

    gemm.abi_version = 2;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_BAD_ABI);
    gemm.abi_version = 1;
    result.struct_size = 31;
    result.status = -123;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_BAD_ABI);
    REQUIRE(result.status == -123);
    result.struct_size = sizeof(result);

    request.abi_version = 2;
    REQUIRE(submit(&gemm, &request, &result) == SIMPLE_CUTLASS_BAD_ABI);
    request.abi_version = 1;
    request.workspace_capacity_bytes = 4;
    REQUIRE(submit(&gemm, &request, &result) == SIMPLE_CUTLASS_BAD_WORKSPACE);
    REQUIRE(result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);

    gemm.a_capacity_bytes = 5;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_BAD_SPANS);
    gemm.a_capacity_bytes = 6;
    gemm.d_address = gemm.a_address;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_BAD_SPANS);
    gemm.d_address = 0x30002;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    gemm.d_address = 0x30000;
    ++gemm.a_address;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    --gemm.a_address;
    ++gemm.b_address;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_CANNOT_IMPLEMENT);
    --gemm.b_address;

    gemm.k = 0;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_BAD_DESCRIPTOR);
    gemm.k = SIMPLE_CUTLASS_MAX_DIMENSION_V1 + 1;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_BAD_DESCRIPTOR);

    gemm.m = 5;
    gemm.n = 3;
    gemm.k = 7;
    gemm.a_capacity_bytes = 70;
    gemm.b_capacity_bytes = 42;
    gemm.d_capacity_bytes = 60;
    REQUIRE(inspect(&gemm, &result) == SIMPLE_CUTLASS_OK);
    REQUIRE(result.workspace_bytes == 0 && result.phase == SIMPLE_CUTLASS_PRE_SUBMISSION);
    return 0;
}

int main(int argc, char **argv) {
    REQUIRE(argc == 2);
    void *image = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!image) {
        fprintf(stderr, "dlopen failed: %s\n", dlerror());
        return 1;
    }
    REQUIRE(check_mode(image, "rt_tile_aot_gemm_inspect_v1", "rt_tile_aot_gemm_submit_v1") == 0);
    REQUIRE(check_mode(image, "rt_tile_aot_gemm_relu_inspect_v1", "rt_tile_aot_gemm_relu_submit_v1") == 0);
    REQUIRE(dlclose(image) == 0);
    puts("PASS CUTLASS SFFI plain/ReLU ABI, compact odd extents, and pre-context rejection");
    return 0;
}
