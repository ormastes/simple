/* Exercise the shared boot block driver through a complete SD partition.
 * The assembler embeds the independent formatter output as a byte oracle. */
#include "baremetal_stubs.c"

__asm__(".pushsection .rodata\n.global expected_image\nexpected_image:\n"
        ".incbin \"expected.img\"\n.popsection");
extern const uint8_t expected_image[];

static uint32_t read_le_word(const uint8_t *p)
{
    return p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

RuntimeValue spl_start(void)
{
    if (!virtio_blk_init() || !virtio_blk_read_sector(0)) return 1;
    const uint8_t *partition = sector_data() + 446 + 16;
    uint32_t first = read_le_word(partition + 8);
    uint32_t count = read_le_word(partition + 12);
    if (partition[4] != 0xda || count != 2048 || first > UINT32_MAX - count) return 2;
    for (uint32_t i = 0; i < count; ++i) {
        /* Reset with a nonzero used index and continue across ring wraps. */
        if (i == 17 && !virtio_blk_init()) return 3;
        if (!virtio_blk_read_sector(first + i)) return 4;
        for (uint32_t j = 0; j < 512; ++j)
            if (sector_data()[j] != expected_image[i * 512 + j]) return 5;
    }
    uart_puts(g_blk_mmio[1] == 1 ? "RV64_NVFS_BYTES_OK legacy\n" :
                                  "RV64_NVFS_BYTES_OK modern\n");
    return 0;
}
