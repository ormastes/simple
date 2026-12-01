#include <cuda.h>
#include <dlfcn.h>
#include <math.h>
#include "simple_cutlass_aot_v1.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_OPERANDS = 4096, MAX_OUTPUT = 4096, GUARDS = 4 };

typedef struct Dimensions {
    int rows;
    int cols;
    int inner;
} Dimensions;
typedef int32_t (*Inspect)(const SimpleCutlassGemmV1*, SimpleCutlassGemmResultV1*);
typedef int32_t (*Submit)(const SimpleCutlassGemmV1*, const SimpleCutlassSubmitV1*, SimpleCutlassGemmResultV1*);

typedef struct Aot {
    Inspect inspect;
    Submit submit;
    CUcontext context;
    CUstream stream;
    int relu;
} Aot;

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

static void inputs(unsigned example, uint16_t *left, uint16_t *right, Dimensions dims) {
    const uint16_t finite[] = {0x3c00, 0x4000, 0xbc00, 0xc200, 0x3800, 1, 0x8400};
    unsigned left_count = (unsigned)(dims.rows * dims.inner);
    unsigned right_count = (unsigned)(dims.inner * dims.cols);
    uint32_t random = UINT32_C(0x3af87ad9);
    for (unsigned i = 0; i < left_count + right_count; ++i) {
        uint16_t value;
        if (example == 2) {
            value = i < left_count ? 0x8000 : 0x3c00;
        } else if (example == 3) {
            random = random * UINT32_C(1664525) + UINT32_C(1013904223);
            value = (uint16_t)(random >> 16) & 0xfbff;
        } else {
            value = finite[(i + i / 6) % (sizeof(finite) / sizeof(*finite))];
        }
        if (i < left_count)
            left[i] = value;
        else
            right[i - left_count] = value;
    }
    if (example == 1 && left_count > 1 && right_count > 13) {
        left[0] = 0x7c00;
        left[1] = 0xfe01;
        right[3] = 0x8000;
        right[7] = 0xfc00;
        right[13] = 0x7c00;
    }
}

static float reference(const uint16_t *left, const uint16_t *right, Dimensions dims,
                       int row, int col, int relu) {
    volatile float accumulator = 0.0f;
    for (int inner = 0; inner < dims.inner; ++inner) {
        volatile float product = binary16(left[row * dims.inner + inner]) *
                                 binary16(right[inner * dims.cols + col]);
        accumulator = accumulator + product;
    }
    return relu && accumulator < 0.0f ? 0.0f : accumulator;
}

static int check_shape(Aot mode, CUdeviceptr left_device, CUdeviceptr right_device,
                       CUdeviceptr output_device, Dimensions dims) {
    uint16_t left[MAX_OPERANDS] = {0};
    uint16_t right[MAX_OPERANDS] = {0};
    uint32_t output[MAX_OUTPUT + GUARDS];
    int count = dims.rows * dims.cols;
    int left_count = dims.rows * dims.inner;
    int right_count = dims.inner * dims.cols;
    if (count <= 0 || count > MAX_OUTPUT || left_count > MAX_OPERANDS || right_count > MAX_OPERANDS)
        return 1;
    SimpleCutlassGemmV1 gemm = {
        .struct_size = sizeof(gemm), .abi_version = 1,
        .m = (uint32_t)dims.rows, .n = (uint32_t)dims.cols, .k = (uint32_t)dims.inner,
        .a_address = left_device, .b_address = right_device, .d_address = output_device,
        .a_capacity_bytes = ((uint64_t)left_count + 1) / 2 * 4, .b_capacity_bytes = ((uint64_t)right_count + 1) / 2 * 4,
        .d_capacity_bytes = (uint64_t)count * sizeof(float)
    };
    SimpleCutlassSubmitV1 request = {
        .struct_size = sizeof(request), .abi_version = 1,
        .expected_context = (uintptr_t)mode.context, .stream = (uintptr_t)mode.stream,
    };
    for (unsigned example = 0; example < 4; ++example) {
        inputs(example, left, right, dims);
        if (left_count > 0)
            CHECK(cuMemcpyHtoD(left_device, left, (size_t)left_count * sizeof(*left)));
        if (right_count > 0)
            CHECK(cuMemcpyHtoD(right_device, right, (size_t)right_count * sizeof(*right)));
        CHECK(cuMemsetD32(output_device, poison, MAX_OUTPUT + GUARDS));
        SimpleCutlassGemmResultV1 result = {.struct_size = sizeof(result), .abi_version = 1};
        if (mode.inspect(&gemm, &result) != 0 || result.phase != SIMPLE_CUTLASS_PRE_SUBMISSION || result.workspace_bytes != 0)
            return 5;
        if (mode.submit(&gemm, &request, &result) != 0 || result.phase != SIMPLE_CUTLASS_ENQUEUED) {
            fprintf(stderr, "submit failed status=%d phase=%u cuda=%d producer=%d\n",
                    result.status, result.phase, result.cuda_driver_status, result.cutlass_status);
            return 6;
        }
        CHECK(cuCtxSynchronize());
        CHECK(cuMemcpyDtoH(output, output_device, sizeof(output)));
        for (int index = 0; index < count; ++index) {
            float expected = reference(left, right, dims, index / dims.cols, index % dims.cols, mode.relu);
            int matches = isnan(expected) ? isnan(from_bits(output[index]))
                                          : bits_of(expected) == output[index];
            if (!matches) {
                fprintf(stderr, "%dx%dx%d case %u lane %d: 0x%08x expected 0x%08x\n",
                        dims.rows, dims.cols, dims.inner, example, index, output[index], bits_of(expected));
                return 3;
            }
        }
        for (int index = count; index < MAX_OUTPUT + GUARDS; ++index) {
            if (output[index] != poison) return 4;
        }
    }
    printf("PASS %dx%dx%d relu=%d stream=%s\n", dims.rows, dims.cols, dims.inner, mode.relu, mode.stream ? "explicit" : "legacy");
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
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
    CHECK(cuCtxCreate(&context, NULL, CU_CTX_SCHED_AUTO, device));
    CUstream stream;
    CHECK(cuStreamCreate(&stream, CU_STREAM_NON_BLOCKING));
    void *image = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!image) {
        fprintf(stderr, "dlopen: %s\n", dlerror());
        return 7;
    }
    const Aot routes[] = {
        {(Inspect)dlsym(image, "rt_tile_aot_gemm_inspect_v1"), (Submit)dlsym(image, "rt_tile_aot_gemm_submit_v1"), context, NULL, 0},
        {(Inspect)dlsym(image, "rt_tile_aot_gemm_relu_inspect_v1"), (Submit)dlsym(image, "rt_tile_aot_gemm_relu_submit_v1"), context, stream, 1},
        {(Inspect)dlsym(image, "rt_tile_aot_gemm_relu_inspect_v1"), (Submit)dlsym(image, "rt_tile_aot_gemm_relu_submit_v1"), context, NULL, 1},
        {(Inspect)dlsym(image, "rt_tile_aot_gemm_inspect_v1"), (Submit)dlsym(image, "rt_tile_aot_gemm_submit_v1"), context, stream, 0},
    };
    CUdeviceptr left_device, right_device, output_device;
    CHECK(cuMemAlloc(&left_device, MAX_OPERANDS * sizeof(uint16_t)));
    CHECK(cuMemAlloc(&right_device, MAX_OPERANDS * sizeof(uint16_t)));
    CHECK(cuMemAlloc(&output_device, (MAX_OUTPUT + GUARDS) * sizeof(uint32_t)));

    const Dimensions cases[] = {
        {3, 5, 7}, {7, 5, 1}, {4, 3, 2}, {9, 7, 13}, {7, 11, 33}, {64, 34, 7},
    };
    for (unsigned mode = 0; mode < sizeof(routes) / sizeof(*routes); ++mode) {
        if (!routes[mode].inspect || !routes[mode].submit) return 8;
        for (unsigned index = 0; index < sizeof(cases) / sizeof(*cases); ++index) {
            int result = check_shape(routes[mode], left_device, right_device, output_device, cases[index]);
            if (result != 0) return result;
        }
    }

    CHECK(cuMemFree(output_device));
    CHECK(cuMemFree(right_device));
    CHECK(cuMemFree(left_device));
    CHECK(cuCtxSynchronize());
    if (dlclose(image) != 0) return 9;
    CHECK(cuStreamDestroy(stream));
    CHECK(cuCtxDestroy(context));
    puts("PASS TileLang AOT wrapper on GB10, both epilogues and both stream modes");
    return 0;
}
