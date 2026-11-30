#include <cuda.h>
#include <math.h>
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
                       int row, int col) {
    volatile float accumulator = 0.0f;
    for (int inner = 0; inner < dims.inner; ++inner) {
        volatile float product = binary16(left[row * dims.inner + inner]) *
                                 binary16(right[inner * dims.cols + col]);
        accumulator = accumulator + product;
    }
    return accumulator < 0.0f ? 0.0f : accumulator;
}

static int check_shape(CUfunction kernel, CUdeviceptr left_device, CUdeviceptr right_device,
                       CUdeviceptr output_device, Dimensions dims) {
    uint16_t left[MAX_OPERANDS] = {0};
    uint16_t right[MAX_OPERANDS] = {0};
    uint32_t output[MAX_OUTPUT + GUARDS];
    int count = dims.rows * dims.cols;
    int left_count = dims.rows * dims.inner;
    int right_count = dims.inner * dims.cols;
    if (count <= 0 || count > MAX_OUTPUT || left_count > MAX_OPERANDS || right_count > MAX_OPERANDS)
        return 1;
    void *parameters[] = {&left_device, &output_device, &right_device, &dims.cols, &dims.inner, &dims.rows};
    for (unsigned example = 0; example < 4; ++example) {
        inputs(example, left, right, dims);
        if (left_count > 0)
            CHECK(cuMemcpyHtoD(left_device, left, (size_t)left_count * sizeof(*left)));
        if (right_count > 0)
            CHECK(cuMemcpyHtoD(right_device, right, (size_t)right_count * sizeof(*right)));
        CHECK(cuMemsetD32(output_device, poison, MAX_OUTPUT + GUARDS));
        CHECK(cuLaunchKernel(kernel, (unsigned)(count + 31) / 32, 1, 1, 32, 1, 1, 0, NULL, parameters, NULL));
        CHECK(cuCtxSynchronize());
        CHECK(cuMemcpyDtoH(output, output_device, sizeof(output)));
        for (int index = 0; index < count; ++index) {
            float expected = reference(left, right, dims, index / dims.cols, index % dims.cols);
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
    printf("PASS %dx%dx%d\n", dims.rows, dims.cols, dims.inner);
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
    CHECK(cuDevicePrimaryCtxRetain(&context, device));
    CHECK(cuCtxSetCurrent(context));
    CUmodule module;
    CHECK(cuModuleLoad(&module, argv[1]));
    CUfunction kernel;
    CHECK(cuModuleGetFunction(&kernel, module, "ordered_tile_kernel"));

    CUdeviceptr left_device, right_device, output_device;
    CHECK(cuMemAlloc(&left_device, MAX_OPERANDS * sizeof(uint16_t)));
    CHECK(cuMemAlloc(&right_device, MAX_OPERANDS * sizeof(uint16_t)));
    CHECK(cuMemAlloc(&output_device, (MAX_OUTPUT + GUARDS) * sizeof(uint32_t)));

    const Dimensions cases[] = {
        {1, 1, 0}, {3, 5, 7}, {7, 5, 1}, {4, 3, 2}, {9, 7, 13}, {7, 11, 33}, {64, 34, 7},
    };
    for (unsigned index = 0; index < sizeof(cases) / sizeof(*cases); ++index) {
        int result = check_shape(kernel, left_device, right_device, output_device, cases[index]);
        if (result != 0) return result;
    }

    CHECK(cuMemFree(output_device));
    CHECK(cuMemFree(right_device));
    CHECK(cuMemFree(left_device));
    CHECK(cuModuleUnload(module));
    CHECK(cuCtxSetCurrent(NULL));
    CHECK(cuDevicePrimaryCtxRelease(device));
    puts("PASS dynamic TileLang ordered Tile CUDA oracle and guard words");
    return 0;
}
