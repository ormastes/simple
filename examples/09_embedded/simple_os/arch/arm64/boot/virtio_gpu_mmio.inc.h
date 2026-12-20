/* Single-owner boot display, QEMU virt coherent DMA, modern MMIO only.
 * Reuse the network transport's eight-entry split queue layout and setup.
 * Dedicated static storage stays pinned even after a device timeout. */
#define GPU_REG(reg) arm_gpu_mmio[VMMIO_##reg / 4U]
#define GPU_BARRIER() __asm__ volatile("dsb sy" ::: "memory")
static volatile uint32_t *arm_gpu_mmio;
static uint32_t arm_gpu_width, arm_gpu_height;
static struct {
    struct arm64_virtq_desc desc[ARM64_NET_QUEUE_SIZE];
    struct arm64_net_avail avail;
    struct arm64_net_used used;
    uint32_t request[14], reply[6];
    uint32_t pixels[640 * 480] __attribute__((aligned(64)));
} arm_gpu_dma __attribute__((aligned(4096)));

int64_t rt_arm64_virtio_gpu_reset(void)
{
    arm_gpu_width = arm_gpu_height = 0;
    if (!arm_gpu_mmio) return 0;
    GPU_REG(STATUS) = 0;
    GPU_BARRIER();
    if (!arm64_virtio_input_wait_reset(arm_gpu_mmio)) return -1;
    GPU_BARRIER();
    arm_gpu_mmio = 0;
    return 0;
}

static int arm_gpu_command(uint32_t opcode, const uint32_t *body, unsigned words)
{
    if (GPU_REG(STATUS) != 15U || words > 8) return 0;
    uint16_t index = arm_gpu_dma.avail.idx;
    unsigned slot = index % ARM64_NET_QUEUE_SIZE;
    uint16_t next = (uint16_t)(index + 1);
    arm_gpu_dma.request[0] = opcode;
    for (unsigned i = 0; i < words; i++) arm_gpu_dma.request[6 + i] = body[i];
    ARM64_DMA_WRITE_ONCE(arm_gpu_dma.reply[0], 0);
    arm_gpu_dma.desc[0] = (struct arm64_virtq_desc){
        (uintptr_t)arm_gpu_dma.request, 24 + words * 4, 1, 1};
    arm_gpu_dma.desc[1] = (struct arm64_virtq_desc){
        (uintptr_t)arm_gpu_dma.reply, 24, VIRTQ_DESC_F_WRITE, 0};
    arm_gpu_dma.avail.ring[slot] = 0;
    GPU_BARRIER();
    ARM64_DMA_WRITE_ONCE(arm_gpu_dma.avail.idx, next);
    GPU_BARRIER();
    GPU_REG(QUEUE_NOTIFY) = 0;
    for (unsigned poll = 0; poll < 10000000U; poll++) {
        uint16_t done = ARM64_DMA_READ_ONCE(arm_gpu_dma.used.idx);
        if (done == index) continue;
        GPU_BARRIER();
        GPU_REG(INTERRUPT_ACK) = GPU_REG(INTERRUPT_STATUS);
        return done == next && GPU_REG(STATUS) == 15U &&
               ARM64_DMA_READ_ONCE(arm_gpu_dma.used.ring[slot].id) == 0 &&
               ARM64_DMA_READ_ONCE(arm_gpu_dma.used.ring[slot].len) == 24 &&
               ARM64_DMA_READ_ONCE(arm_gpu_dma.reply[0]) == 0x1100;
    }
    return 0;
}

int64_t rt_arm64_virtio_gpu_init(uint64_t width, uint64_t height)
{
    if (!width || !height || width > 640 || height > 480) return -22;
    if (rt_arm64_virtio_gpu_reset() != 0) return -5;
    if (!arm64_virtio_dma_region_valid((uintptr_t)&arm_gpu_dma, sizeof(arm_gpu_dma),
            4096, ARM64_VIRTIO_DMA_WINDOW_BEGIN, ARM64_VIRTIO_DMA_WINDOW_END)) return -14;
    for (unsigned i = 0; i < ARM64_VIRTIO_MMIO_SLOTS; i++) {
        volatile uint32_t *dev = (volatile uint32_t *)(ARM64_VIRTIO_MMIO_BASE +
                                                       i * ARM64_VIRTIO_MMIO_STRIDE);
        if (dev[VMMIO_MAGIC / 4] == ARM64_VIRTIO_MAGIC &&
            dev[VMMIO_VERSION / 4] == 2 && dev[VMMIO_DEVICE_ID / 4] == 16) {
            arm_gpu_mmio = dev;
            break;
        }
    }
    if (!arm_gpu_mmio) return -19;
    GPU_REG(STATUS) = 0;
    GPU_BARRIER();
    if (!arm64_virtio_input_wait_reset(arm_gpu_mmio)) return -5;
    GPU_BARRIER();
    arm64_net_zero(&arm_gpu_dma, sizeof(arm_gpu_dma));
    GPU_REG(STATUS) = 1;
    GPU_REG(STATUS) = 3;
    GPU_REG(DEVICE_FEATURES_SEL) = 1;
    if (!(GPU_REG(DEVICE_FEATURES) & 1)) goto failed;
    GPU_REG(DRIVER_FEATURES_SEL) = 1;
    GPU_REG(DRIVER_FEATURES) = 1; /* VERSION_1 */
    GPU_REG(DRIVER_FEATURES_SEL) = 0;
    GPU_REG(DRIVER_FEATURES) = 0;
    GPU_REG(STATUS) = 11;
    if (GPU_REG(STATUS) != 11 || !arm64_net_setup_queue(arm_gpu_mmio, 0,
            arm_gpu_dma.desc, &arm_gpu_dma.avail, &arm_gpu_dma.used)) goto failed;
    GPU_BARRIER();
    GPU_REG(STATUS) = 15;
    /* BGRA8 resource 1, single contiguous backing, scanout 0. */
    if (!arm_gpu_command(0x101, (uint32_t[]){1, 1, width, height}, 4) ||
        !arm_gpu_command(0x106, (uint32_t[]){1, 1, (uintptr_t)arm_gpu_dma.pixels,
                         0, width * height * 4, 0}, 6) ||
        !arm_gpu_command(0x103, (uint32_t[]){0, 0, width, height, 0, 1}, 6)) goto failed;
    arm_gpu_width = width;
    arm_gpu_height = height;
    return 0;
failed:
    rt_arm64_virtio_gpu_reset();
    return -5;
}

uint64_t rt_arm64_virtio_gpu_framebuffer(void)
{
    return arm_gpu_width ? (uintptr_t)arm_gpu_dma.pixels : 0;
}

int64_t rt_arm64_virtio_gpu_present(uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    if (!arm_gpu_width) return -19;
    if (!w || !h || x >= arm_gpu_width || y >= arm_gpu_height) return -22;
    if (w > arm_gpu_width - x) w = arm_gpu_width - x;
    if (h > arm_gpu_height - y) h = arm_gpu_height - y;
    uint32_t offset = (y * arm_gpu_width + x) * 4;
    if (arm_gpu_command(0x105, (uint32_t[]){x, y, w, h, offset, 0, 1, 0}, 8) &&
        arm_gpu_command(0x104, (uint32_t[]){x, y, w, h, 1, 0}, 6)) return 0;
    rt_arm64_virtio_gpu_reset();
    return -5;
}
#undef GPU_REG
#undef GPU_BARRIER
