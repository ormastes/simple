// Exercise the SimpleOS framebuffer ABI with the ARM64 boot runtime GPU queue.
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"

__asm__(".text\n.global probe_start\nprobe_start:\nldr x0,=0x48000000\nmov "
        "sp,x0\nmov x0,#0x300000\nmsr cpacr_el1,x0\nisb\nbl probe\nb .");
#define WIDTH 320
#define HEIGHT 200
static void say(const char *s)
{
    while (*s) *(volatile unsigned *)0x09000000 = *s++;
}

static void require(int ok)
{
    if (!ok) {
        say("SCANOUT_FAIL\n");
        for (;;) __asm__ volatile("wfi");
    }
}

static void draw(unsigned x, unsigned y, unsigned w, unsigned h, int update)
{
    uint32_t *pixels = (uint32_t *)rt_arm64_virtio_gpu_framebuffer();
    require(pixels != 0);
    for (unsigned row = y; row < y+h; row++) {
        for (unsigned col = x; col < x+w; col++) {
            unsigned off = (row * WIDTH + col) * 4;
            unsigned color = update ? 0xff11cc77 : 0xff000055 | (col & 255) << 16 | row << 8;
            for (unsigned i = 0; i < 4; i++)
                rt_framebuffer_write(ENCODE_PTR(pixels), ENCODE_INT(off+i),
                                     ENCODE_INT((color >> (8*i)) & 255));
        }
    }
    require(rt_arm64_virtio_gpu_present(x, y, w, h) == 0);
}

static void wait_for(unsigned key)
{
    while (*(volatile unsigned *)0x09000018 & 16) {}
    require((*(volatile unsigned *)0x09000000 & 255) == key);
}

void probe(void)
{
    require(rt_arm64_virtio_gpu_init(641, HEIGHT) == -22);
    require(rt_arm64_virtio_gpu_present(0, 0, 1, 1) == -19);
    require(rt_arm64_virtio_gpu_init(WIDTH, HEIGHT) == 0);
    require(rt_arm64_virtio_gpu_present(WIDTH, 0, 1, 1) == -22);
    require(rt_arm64_virtio_gpu_present(0, 0, 0, 1) == -22);
    draw(0, 0, WIDTH, HEIGHT, 0);
    say("FRAME_ONE\n");
    wait_for('2');
    draw(19, 31, 103, 77, 1);
    say("FRAME_TWO\n");
    wait_for('3');
    // Cross the eight-entry ring boundary, then test clipping on both axes.
    uint32_t *pixels = (uint32_t *)rt_arm64_virtio_gpu_framebuffer();
    pixels[WIDTH * HEIGHT - 1] = 0xffee1234;
    require(rt_arm64_virtio_gpu_present(WIDTH-1, HEIGHT-1, ~0ULL, ~0ULL) == 0);
    say("FRAME_THREE\n");
    wait_for('4');
    require(rt_arm64_virtio_gpu_reset() == 0);
    require(rt_arm64_virtio_gpu_framebuffer() == 0);
    require(rt_arm64_virtio_gpu_present(0, 0, 1, 1) == -19);
    require(rt_arm64_virtio_gpu_init(WIDTH, HEIGHT) == 0);
    require(rt_arm64_virtio_gpu_present(0, 0, WIDTH, HEIGHT) == 0);
    say("FRAME_FOUR\n");
}
