/* Selfcheck for runtime_directx_core.c command replay (clear/rect/image).
 * Skips (exit 0) when no D3D11 hardware device is available or off Windows.
 * Build (llvm-mingw): clang -I src/runtime src/runtime/test/directx_core_replay_selfcheck.c
 *   src/runtime/runtime_directx_core.c -ld3d11 -ldxgi; on other hosts link without the libs. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

int64_t rt_directx_execute_readback_checked(int64_t width, int64_t height,
                                            const int64_t *words, int64_t words_len,
                                            uint32_t *out, int64_t out_len);
int64_t rt_directx_hardware_adapter_identity(void);

enum { ADAPTER_WORDS = 2, MAX_PIXELS = 7 * 3 };

static const uint32_t asymmetric_image[2][3] = {
    {0xff0d291bu, 0xff3075a2u, 0xffeaf168u},
    {0xff91bd42u, 0xff6b12d7u, 0xfffa3e81u},
};

static uint32_t original_pixel(int x, int y) {
    if (x == 3 && y == 3) return 0xff0000ffu;
    if (x >= 1 && x <= 2 && y >= 1 && y <= 2) return 0xff00ff00u;
    return 0xffff0000u;
}

/* Evaluate the intended scene, independently of the DX11 stream encoding.
 * The later image wins at the overlap with the middle row of the rectangle. */
static uint32_t mixed_pixel(int x, int y) {
    if (x >= 4 && y <= 1) return asymmetric_image[y][x - 4];
    if (x >= 1 && x <= 4 && y >= 1) return 0x7f083fcau;
    return 0x40123456u;
}

static uint32_t image_first_pixel(int x, int y) {
    if (x == 1) return 0xffba2d19u;
    return asymmetric_image[y][x];
}

static void set_image_payload(int64_t *payload) {
    for (int y = 0; y < 2; y++) {
        for (int x = 0; x < 3; x++) payload[y * 3 + x] = asymmetric_image[y][x];
    }
}

static int check_frame(const char *name, int width, int height, const int64_t *words,
                       int64_t words_len, uint64_t expected_adapter, uint32_t (*pixel)(int, int)) {
    uint32_t out[ADAPTER_WORDS + MAX_PIXELS] = {0};
    int64_t out_len = ADAPTER_WORDS + width * height;
    if (rt_directx_execute_readback_checked(width, height, words, words_len, out, out_len) <= 0) {
        printf("FAIL %s readback returned 0\n", name);
        return 1;
    }
    uint64_t adapter = (uint64_t)out[0] | ((uint64_t)out[1] << 32);
    if (adapter != expected_adapter) {
        printf("FAIL %s adapter %" PRIx64 " expected %" PRIx64 "\n", name, adapter, expected_adapter);
        return 1;
    }
    for (int y = 0; y < height; y++) {
        for (int x = 0; x < width; x++) {
            uint32_t expected = pixel(x, y);
            uint32_t actual = out[ADAPTER_WORDS + y * width + x];
            if (actual != expected) {
                printf("FAIL %s (%d,%d) actual %08" PRIx32 " expected %08" PRIx32 "\n",
                       name, x, y, actual, expected);
                return 1;
            }
        }
    }
    return 0;
}

static int check_invalid(const char *name, const int64_t *words, int64_t words_len, int64_t out_len) {
    const uint32_t sentinel = 0x6b950a4fu;
    uint32_t out[ADAPTER_WORDS + 16];
    for (int i = 0; i < ADAPTER_WORDS + 16; i++) out[i] = sentinel;
    if (rt_directx_execute_readback_checked(4, 4, words, words_len, out, out_len) != 0) {
        printf("FAIL %s accepted\n", name);
        return 1;
    }
    for (int i = 0; i < ADAPTER_WORDS + 16; i++) {
        if (out[i] != sentinel) {
            printf("FAIL %s wrote output word %d\n", name, i);
            return 1;
        }
    }
    return 0;
}

int main(void) {
    int64_t identity = rt_directx_hardware_adapter_identity();
    if (identity == 0) {
        printf("SKIP directx_core_replay_selfcheck: no D3D11 hardware device\n");
        return 0;
    }

    /* 4x4 original stream: clear, 2x2 rect, then a 1x1 image. */
    int64_t original[29] = {
        0x44583131, 1, 3, 29,
        1, 8, 0, 0, 0, 0, 0xffff0000, 0,
        2, 8, 1, 1, 2, 2, 0xff00ff00, 0,
        3, 9, 3, 3, 1, 1, 0, 1, 0xff0000ff,
    };
    /* 7x3: asymmetric opaque image overlaps a rect with distinct RGBA bytes. */
    int64_t mixed[34] = {
        0x44583131, 1, 3, 34,
        1, 8, 0, 0, 0, 0, 0x40123456, 0,
        2, 8, 1, 1, 4, 2, 0x7f083fca, 0,
        3, 14, 4, 0, 3, 2, 0, 6,
    };
    set_image_payload(mixed + 28);
    /* 3x2: full opaque image initializes the target, then overwrite its center column. */
    int64_t image_first[26] = {
        0x44583131, 1, 2, 26,
        3, 14, 0, 0, 3, 2, 0, 6,
        0, 0, 0, 0, 0, 0,
        2, 8, 1, 0, 1, 2, 0xffba2d19, 0,
    };
    set_image_payload(image_first + 12);

    int fails = check_frame("original", 4, 4, original, 29, (uint64_t)identity, original_pixel);
    fails += check_frame("mixed", 7, 3, mixed, 34, (uint64_t)identity, mixed_pixel);
    fails += check_frame("image-first", 3, 2, image_first, 26, (uint64_t)identity, image_first_pixel);
    fails += check_invalid("short output", original, 29, ADAPTER_WORDS + 15);
    original[3] = 28;
    fails += check_invalid("bad stream", original, 29, ADAPTER_WORDS + 16);
    if (fails) return 1;
    printf("PASS directx_core_replay_selfcheck\n");
    return 0;
}
