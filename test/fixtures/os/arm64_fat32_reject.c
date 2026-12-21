/* Exercise admission on real VirtIO media. The host independently checks
 * errno, descriptor availability, and the entire disk after each boot. */
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"

void spl_start(void)
{
    uint64_t root = rt_arm64_user_as_create();
    if (root && !simpleos_nvme_init()) {
        rt_arm64_record_user_handoff(0x1000, 0x10ff0, root);
        int slot = svc_fd_alloc();
        int64_t fd = arm64_preopen_fat32_sector(root, (const uint8_t *)"NOTE    TXT",
                                                TEST_LBA, 17);
        serial_puts("DEVICE_RO=");
        serial_put_dec(g_simpleos_blk_read_only);
        serial_puts(" FLUSH=");
        serial_put_dec(g_simpleos_blk_flush_supported);
        serial_puts("\n");
        if (fd < 0 && slot >= 3 && slot == svc_fd_alloc()) {
            serial_puts("PREOPEN_REJECT_ERRNO=");
            serial_put_dec(-fd);
        } else {
            serial_puts("UNEXPECTED_FD=");
            serial_put_dec(fd);
        }
        serial_puts("\n");
    }
    register uint64_t psci __asm__("x0") = 0x84000008U;
    __asm__ volatile("hvc #0" : "+r"(psci) : : "memory");
}
