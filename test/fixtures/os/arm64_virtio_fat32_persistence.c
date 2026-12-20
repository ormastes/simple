// QEMU virt scratch-image probe. The production bridge and FAT32 reader are linked separately.
#include <stddef.h>
#include <stdint.h>
extern long simpleos_nvme_init(void),
    simpleos_fat32_read_path(const char *, long);
extern long simpleos_nvme_read_sector(uint64_t, uint64_t, uint64_t);
extern long simpleos_nvme_write_sector(uint64_t, uint64_t, uint64_t);
extern long simpleos_nvme_flush(uint64_t);
extern uint64_t simpleos_fat32_path_read_buffer_addr(void),
    rt_arm_virtio_blk_set_mmio_base(uint64_t);
__asm__(".text\n.global probe_start\nprobe_start:\nldr x0,=0x48000000\nmov "
        "sp,x0\nmov x0,#0x300000\nmsr cpacr_el1,x0\nisb\nbl probe\nb .");
static void say(const char *s)
{
    while (*s)
        *(volatile unsigned *)0x09000000 = *s++;
}
static unsigned char sector[512];
static const char before[] = "SIMPLEOS_PERSIST_BEFORE_8E1376FB";
static const char after[] = "SIMPLEOS_PERSIST_AFTER__8E1376FB";
static int equal(const unsigned char *a, const char *b)
{
    for (unsigned i = 0; i < sizeof(before) - 1; i++)
        if (a[i] != (unsigned char)b[i])
            return 0;
    return 1;
}
void probe(void)
{
    for (uint64_t base = 0x0a000000; base < 0x0a004000; base += 0x200) {
        volatile unsigned *mmio = (void *)base;
        if (mmio[0] == 0x74726976 && mmio[2] == 2) {
            rt_arm_virtio_blk_set_mmio_base(base);
            break;
        }
    }
    if (simpleos_nvme_init() || simpleos_fat32_read_path("/PERSIST.TXT", 12)) {
        say("FAT32_READ_FAIL\n");
        return;
    }
    const unsigned char *buf = (void *)simpleos_fat32_path_read_buffer_addr();
    if (equal(buf, after)) {
        say("FAT32_PERSIST_REBOOT_OK\n");
        return;
    }
    if (!equal(buf, before) ||
        simpleos_nvme_read_sector(0, TEST_LBA, (uintptr_t)sector) ||
        !equal(sector, before)) {
        say("FAT32_FIXTURE_FAIL\n");
        return;
    }
    for (unsigned i = 0; i < sizeof(after) - 1; i++)
        sector[i] = (unsigned char)after[i];
    if (simpleos_nvme_write_sector(1, TEST_LBA, (uintptr_t)sector) != -19) {
        say("FAT32_DEVICE_FAIL\n");
        return;
    }
    long result = simpleos_nvme_write_sector(0, TEST_LBA, (uintptr_t)sector);
    if (result == -30) {
        say("FAT32_READONLY_OK\n");
        return;
    }
    if (result) {
        say("FAT32_SECTOR_WRITE_FAIL\n");
        return;
    }
    if (simpleos_nvme_flush(1) != -19) {
        say("FAT32_FLUSH_DEVICE_FAIL\n");
        return;
    }
    int64_t flush_result = simpleos_nvme_flush(0);
    if (flush_result == -5) {
        say("FAT32_FLUSH_IO_ERROR\n");
        return;
    }
    if (flush_result != 0) {
        say("FAT32_FLUSH_FAIL\n");
        return;
    }
    if (simpleos_fat32_read_path("/PERSIST.TXT", 12) || !equal(buf, after)) {
        say("FAT32_READ_BACK_FAIL\n");
        return;
    }
    say("FAT32_PERSIST_FLUSH_OK\n");
}
