// Exercise the SimpleOS framebuffer ABI with a fixture-owned modern GPU queue.
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"

__asm__(".text\n.global probe_start\nprobe_start:\nldr x0,=0x48000000\nmov "
        "sp,x0\nmov x0,#0x300000\nmsr cpacr_el1,x0\nisb\nbl probe\nb .");
#define WIDTH 320
#define HEIGHT 200
#define GPU(off) gpu[(off) / 4]
#define BARRIER() __asm__ volatile("dsb sy" ::: "memory")
static volatile uint32_t *gpu;
static uint32_t pixels[WIDTH * HEIGHT] __attribute__((aligned(4096)));
static struct arm64_virtq_desc descriptors[8] __attribute__((aligned(16)));
static volatile uint16_t available[11] __attribute__((aligned(16)));
static volatile struct {
    uint16_t flags, idx;
    struct arm64_virtq_used_elem ring[8];
    uint16_t event;
} completed __attribute__((aligned(16)));
static uint32_t request[14];
static volatile uint32_t reply[6];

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

static void send_gpu(uint32_t opcode, const uint32_t *body, unsigned words)
{
    unsigned slot = available[1] % 8;
    request[0] = opcode;
    for (unsigned i = 0; i < words; i++) request[6 + i] = body[i];
    reply[0] = 0;
    descriptors[0] = (struct arm64_virtq_desc){(uintptr_t)request, 24 + words * 4, 1, 1};
    descriptors[1] = (struct arm64_virtq_desc){(uintptr_t)reply, sizeof(reply), 2, 0};
    available[2 + slot] = 0;
    BARRIER();
    available[1]++;
    BARRIER();
    GPU(0x50) = 0;
    unsigned budget = 100000000;
    while (completed.idx != available[1] && --budget) {}
    BARRIER();
    require(budget && completed.ring[slot].id == 0 &&
            completed.ring[slot].len == sizeof(reply) && reply[0] == 0x1100);
    GPU(0x64) = GPU(0x60);
}

static void draw(unsigned x, unsigned y, unsigned w, unsigned h, int update)
{
    for (unsigned row = y; row < y+h; row++) {
        for (unsigned col = x; col < x+w; col++) {
            unsigned off = (row * WIDTH + col) * 4;
            unsigned color = update ? 0xff11cc77 : 0xff000055 | (col & 255) << 16 | row << 8;
            for (unsigned i = 0; i < 4; i++)
                rt_framebuffer_write(ENCODE_PTR(pixels), ENCODE_INT(off+i),
                                     ENCODE_INT((color >> (8*i)) & 255));
        }
    }
    send_gpu(0x105, (uint32_t[]){x,y,w,h,(y*WIDTH+x)*4,0,42,0}, 8);
    if (!update) send_gpu(0x103, (uint32_t[]){0,0,WIDTH,HEIGHT,0,42}, 6);
    send_gpu(0x104, (uint32_t[]){x,y,w,h,42,0}, 6);
}

void probe(void)
{
    for (unsigned i = 0; i < ARM64_VIRTIO_MMIO_SLOTS; i++) {
        gpu = (volatile uint32_t *)(ARM64_VIRTIO_MMIO_BASE + i * ARM64_VIRTIO_MMIO_STRIDE);
        if (GPU(8) == 16) break;
    }
    require(GPU(8) == 16 && GPU(4) == 2);
    GPU(0x70) = 0;
    require(GPU(0x70) == 0);
    GPU(0x70) = 1;
    GPU(0x70) = 3;
    GPU(0x14) = 1;
    require(GPU(0x10) & 1);
    GPU(0x24) = 1;
    GPU(0x20) = 1;
    GPU(0x24) = 0;
    GPU(0x20) = 0;
    GPU(0x70) = 11;
    require(GPU(0x70) == 11);
    GPU(0x30) = 0;
    require(GPU(0x34) >= 8);
    GPU(0x38) = 8;
    GPU(0x80) = (uintptr_t)descriptors;
    GPU(0x90) = (uintptr_t)available;
    GPU(0xa0) = (uintptr_t)&completed;
    GPU(0x44) = 1;
    GPU(0x70) = 15;
    send_gpu(0x101, (uint32_t[]){42,1,WIDTH,HEIGHT}, 4);
    send_gpu(0x106, (uint32_t[]){42,1,(uintptr_t)pixels,0,sizeof(pixels),0}, 6);
    draw(0,0,WIDTH,HEIGHT,0);
    say("FRAME_ONE\n");
    while (*(volatile unsigned *)0x09000018 & 16) {}
    require((*(volatile unsigned *)0x09000000 & 255) == '2');
    draw(19,31,103,77,1);
    say("FRAME_TWO\n");
}
