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

static float reference(const uint16_t *left, const uint16_t *right, int row, int col) {
    volatile float accumulator = 0.0f;
    for (int inner = 0; inner < INNER; ++inner) {
        volatile float product = binary16(left[row * INNER + inner]) *
                                 binary16(right[inner * COLS + col]);
        accumulator = accumulator + product;
    }
    return accumulator < 0.0f ? 0.0f : accumulator;
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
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
    CHECK(cuModuleGetFunction(&kernel, module, argv[2]));

    uint16_t left[ROWS * INNER];
    uint16_t right[INNER * COLS];
    uint32_t output[OUTPUT + GUARDS];
    CUdeviceptr left_device, right_device, output_device;
    CHECK(cuMemAlloc(&left_device, sizeof(left)));
    CHECK(cuMemAlloc(&right_device, sizeof(right)));
    CHECK(cuMemAlloc(&output_device, sizeof(output)));

    void *parameters[] = {&left_device, &right_device, &output_device};
    for (unsigned example = 0; example < 4; ++example) {
        inputs(example, left, right);
        CHECK(cuMemcpyHtoD(left_device, left, sizeof(left)));
        CHECK(cuMemcpyHtoD(right_device, right, sizeof(right)));
        CHECK(cuMemsetD32(output_device, poison, OUTPUT + GUARDS));
        CHECK(cuLaunchKernel(kernel, 1, 1, 1, 128, 1, 1, 0, NULL, parameters, NULL));
        CHECK(cuCtxSynchronize());
        CHECK(cuMemcpyDtoH(output, output_device, sizeof(output)));
        for (int index = 0; index < OUTPUT; ++index) {
            float expected = reference(left, right, index / COLS, index % COLS);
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
        printf("PASS case %u\n", example);
    }

    CHECK(cuMemFree(output_device));
    CHECK(cuMemFree(right_device));
    CHECK(cuMemFree(left_device));
    CHECK(cuModuleUnload(module));
    CHECK(cuCtxSetCurrent(NULL));
    CHECK(cuDevicePrimaryCtxRelease(device));
    puts("PASS CuTe ordered Tile CUDA oracle and guard words");
    return 0;
}
