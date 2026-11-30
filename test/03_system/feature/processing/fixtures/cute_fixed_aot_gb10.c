#define _GNU_SOURCE
#include "simple_cutlass_aot_relu_v1.h"
#include <dlfcn.h>
#include <cuda.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { ROWS = 5, COLS = 3, INNER = 1, OUTPUT = ROWS * COLS, GUARDS = 4 };
static const uint32_t poison = UINT32_C(0x4f123456);

static void check_cuda(CUresult result, const char *call) {
    if (result != CUDA_SUCCESS) {
        const char *description = NULL;
        cuGetErrorString(result, &description);
        fprintf(stderr, "%s: %s (%d)\n", call,
                description ? description : "CUDA error", result);
        exit(2);
    }
}

#define CHECK(call) check_cuda((call), #call)

static float from_bits(uint32_t bits) {
    float result;
    memcpy(&result, &bits, sizeof(result));
    return result;
}

static uint32_t bits_of(float value) {
    uint32_t bits;
    memcpy(&bits, &value, sizeof(bits));
    return bits;
}

static float binary16(uint16_t half) {
    uint32_t sign = (uint32_t)(half & 0x8000) << 16;
    int exponent = (half >> 10) & 31;
    unsigned fraction = half & 1023;
    if (exponent == 31)
        return from_bits(sign | UINT32_C(0x7f800000) | (fraction << 13));
    unsigned significand = exponent == 0 ? fraction : fraction + 1024;
    int power = exponent == 0 ? -24 : exponent - 25;
    return from_bits(sign | bits_of(ldexpf((float)significand, power)));
}

static void inputs(unsigned example, uint16_t *left, uint16_t *right) {
    const uint16_t finite[] = {0x3c00, 0x4000, 0xbc00, 0xc200, 0x3800, 1, 0x8400};
    uint32_t random = UINT32_C(0x3af87ad9);
    for (unsigned i = 0; i < ROWS * INNER + INNER * COLS; ++i) {
        uint16_t value;
        if (example == 2) {
            value = i < ROWS * INNER ? 0x8000 : 0x3c00;
        } else if (example == 3) {
            random = random * UINT32_C(1664525) + UINT32_C(1013904223);
            value = (uint16_t)(random >> 16) & 0xfbff;
        } else {
            value = finite[(i + i / 6) % (sizeof(finite) / sizeof(*finite))];
        }
        if (i < ROWS * INNER)
            left[i] = value;
        else
            right[i - ROWS * INNER] = value;
    }
    if (example == 1) {
        left[0] = 0x7c00;
        left[1] = 0xfe01;
        right[0] = 0x8000;
        right[1] = 0xfc00;
        right[2] = 0x7c00;
    }
}

static float reference(const uint16_t *left, const uint16_t *right, int row, int col, int relu) {
    volatile float accumulator = 0.0f;
    for (int inner = 0; inner < INNER; ++inner) {
        volatile float product = binary16(left[row * INNER + inner]) *
                                 binary16(right[inner * COLS + col]);
        accumulator = accumulator + product;
    }
    return relu && accumulator < 0.0f ? 0.0f : accumulator;
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    void *addon = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!addon) { fprintf(stderr, "%s\n", dlerror()); return 1; }
    int32_t (*inspect[2])(const SimpleCutlassGemmV1 *, SimpleCutlassGemmResultV1 *);
    int32_t (*submit[2])(const SimpleCutlassGemmV1 *, const SimpleCutlassSubmitV1 *, SimpleCutlassGemmResultV1 *);
    const char *inspect_names[] = {"rt_tile_aot_gemm_inspect_v1", "rt_tile_aot_gemm_relu_inspect_v1"};
    const char *submit_names[] = {"rt_tile_aot_gemm_submit_v1", "rt_tile_aot_gemm_relu_submit_v1"};
    for (int i = 0; i < 2; ++i) {
        void *inspect_addr = dlvsym(addon, inspect_names[i], "SIMPLE_TILE_AOT_1.0");
        void *submit_addr = dlvsym(addon, submit_names[i], "SIMPLE_TILE_AOT_1.0");
        if (!inspect_addr || !submit_addr) return 1;
        memcpy(&inspect[i], &inspect_addr, sizeof(inspect[i]));
        memcpy(&submit[i], &submit_addr, sizeof(submit[i]));
    }
    SimpleCutlassGemmV1 gemm = { sizeof(gemm), 1, ROWS, COLS, INNER, 0,
        0x10000, 0x20000, 0x30000, ROWS * 2, COLS * 2, OUTPUT * 4 };
    SimpleCutlassGemmResultV1 result = { sizeof(result), 1, 0, 0, 0, 0, 0 };
    SimpleCutlassSubmitV1 request = { sizeof(request), 1, 0, 0, 0, 0 };
    for (int relu = 0; relu < 2; ++relu) {
        if (inspect[relu](&gemm, &result) != SIMPLE_CUTLASS_OK || result.workspace_bytes) return 2;
        SimpleCutlassGemmV1 bad = gemm;
        --bad.m;
        if (inspect[relu](&bad, &result) != SIMPLE_CUTLASS_BAD_DESCRIPTOR ||
            submit[relu](&bad, &request, &result) != SIMPLE_CUTLASS_BAD_DESCRIPTOR ||
            result.phase != SIMPLE_CUTLASS_PRE_SUBMISSION) return 2;
    }
    puts("PASS exact shape preflight in both exports");
    CHECK(cuInit(0));

    CUdevice device;
    CHECK(cuDeviceGet(&device, 0));
    char name[128];
    CUuuid uuid;
    CHECK(cuDeviceGetName(name, sizeof(name), device));
    CHECK(cuDeviceGetUuid(&uuid, device));
    printf("CUDA device: %s, UUID ", name);
    for (unsigned index = 0; index < sizeof(uuid.bytes); ++index)
        printf("%02x", (unsigned char)uuid.bytes[index]);
    putchar('\n');

    CUcontext context;
    CHECK(cuDevicePrimaryCtxRetain(&context, device));
    CHECK(cuCtxSetCurrent(context));
    CUstream explicit_stream;
    CHECK(cuStreamCreate(&explicit_stream, CU_STREAM_NON_BLOCKING));

    uint16_t left[ROWS * INNER];
    uint16_t right[INNER * COLS];
    uint32_t output[OUTPUT + GUARDS];
    CUdeviceptr left_device, right_device, output_device;
    CHECK(cuMemAlloc(&left_device, sizeof(left)));
    CHECK(cuMemAlloc(&right_device, sizeof(right)));
    CHECK(cuMemAlloc(&output_device, sizeof(output)));

    gemm.a_address = left_device;
    gemm.b_address = right_device;
    gemm.d_address = output_device;
    request.expected_context = (uint64_t)(uintptr_t)context;
    for (unsigned mode = 0; mode < 4; ++mode) {
        const int relu = mode & 1;
        request.stream = mode & 2 ? (uint64_t)(uintptr_t)explicit_stream : 0;
        const CUstream stream = mode & 2 ? explicit_stream : CU_STREAM_LEGACY;
        for (unsigned example = 0; example < 4; ++example) {
            inputs(example, left, right);
            CHECK(cuMemcpyHtoD(left_device, left, sizeof(left)));
            CHECK(cuMemcpyHtoD(right_device, right, sizeof(right)));
            CHECK(cuMemsetD32(output_device, poison, OUTPUT + GUARDS));
            // Establish poison visibility on both default and nonblocking streams.
            CHECK(cuCtxSynchronize());
            const int32_t code = submit[relu](&gemm, &request, &result);
            if (code != SIMPLE_CUTLASS_OK || result.phase != SIMPLE_CUTLASS_ENQUEUED) {
                fprintf(stderr, "submit mode %u: code %d driver %d producer %d phase %u\n",
                    mode, code, result.cuda_driver_status, result.cutlass_status, result.phase);
                return 2;
            }
            CHECK(cuStreamSynchronize(stream));
            CHECK(cuMemcpyDtoH(output, output_device, sizeof(output)));
            for (int index = 0; index < OUTPUT; ++index) {
                float expected = reference(left, right, index / COLS, index % COLS, relu);
                int matches = isnan(expected) ? isnan(from_bits(output[index]))
                                              : bits_of(expected) == output[index];
                if (!matches) {
                    fprintf(stderr, "case %u lane %d: 0x%08x expected 0x%08x\n",
                            example, index, output[index], bits_of(expected));
                    return 3;
                }
            }
            for (unsigned index = OUTPUT; index < OUTPUT + GUARDS; ++index) {
                if (output[index] != poison) return 4;
            }
            printf("PASS case %u relu=%d stream=%s\n", example, relu, mode & 2 ? "explicit" : "legacy");
        }

    }

    CHECK(cuMemFree(output_device));
    CHECK(cuMemFree(right_device));
    CHECK(cuMemFree(left_device));
    CHECK(cuStreamDestroy(explicit_stream));
    if (dlclose(addon) != 0) return 2;
    CHECK(cuCtxSetCurrent(NULL));
    CHECK(cuDevicePrimaryCtxRelease(device));
    puts("PASS CuTe fixed signed ABI adapter on GB10, both epilogues and both stream modes");
    return 0;
}
