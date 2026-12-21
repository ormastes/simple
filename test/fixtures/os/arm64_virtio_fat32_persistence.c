// Include the runtime to place a live descriptor in its private boot table.
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"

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
#if TEST_FLUSH_RETRY
static const char retry[] = "SIMPLEOS_PERSIST_RETRY__8E1376FB";
_Static_assert(sizeof(retry) == sizeof(before), "retry must preserve directory size");
#endif
static void pass(const char *verdict)
{
    say(verdict);
    register uint64_t function_id __asm__("x0") = 0x84000008U; /* PSCI SYSTEM_OFF */
    __asm__ volatile("hvc #0" : "+r"(function_id) : : "memory");
}

static int equal(const unsigned char *a, const char *b)
{
    for (unsigned i = 0; i < sizeof(before) - 1; i++)
        if (a[i] != (unsigned char)b[i])
            return 0;
    return 1;
}
void probe(void)
{
    g_svc_fds[3].used = 1;
    g_svc_fds[3].ram_index = 0;
    if (arm64_svc_file_sync(3) != -95) return;
    g_svc_fds[3].ram_index = -1;
    if (arm64_svc_file_sync(3) != -30) return;
    g_svc_fds[3].used = 0;
    if (arm64_svc_file_sync(3) != -1) return; /* capability owner absent */
    if (arm64_svc_file_sync((1ULL << 32) + 3) != -9) return;
    say("FAT32_SYNC_OWNER_OK\n");
    /* MMIO transports can report a larger maximum than the device's
     * configured queue. Model a controller whose hard limit is 64. */
    static volatile uint32_t small_queue[128] = {
        [0] = 0x74726976, [1] = 2, [2] = 2, [0x010 / 4] = 1,
        [0x034 / 4] = 64
    };
    rt_arm_virtio_blk_set_mmio_base((uintptr_t)small_queue);
    if (simpleos_nvme_init() != -19) return;
    if ((small_queue[0x070 / 4] & (128U | 4U)) != 128U) return;
    if (small_queue[0x038 / 4] || small_queue[0x044 / 4]) return;
    say("FAT32_SMALL_QUEUE_REJECTED\n");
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
#if TEST_FLUSH_RETRY
    if (equal(buf, retry)) {
        pass("FAT32_RETRY_REBOOT_OK\n");
        return;
    }
#endif
    if (equal(buf, after)) {
        pass("FAT32_PERSIST_REBOOT_OK\n");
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
        pass("FAT32_READONLY_OK\n");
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
#if TEST_FLUSH_RETRY
    if (flush_result != -5) {
        say("FAT32_EXPECTED_FLUSH_EIO\n");
        return;
    }
    say("FAT32_FIRST_FLUSH_EIO\n");
    /* Distinct payload proves the same live queue accepted a subsequent write. */
    for (unsigned i = 0; i < sizeof(retry) - 1; i++)
        sector[i] = (unsigned char)retry[i];
    if (simpleos_nvme_write_sector(0, TEST_LBA, (uintptr_t)sector) ||
        simpleos_nvme_flush(0) ||
        simpleos_fat32_read_path("/PERSIST.TXT", 12) || !equal(buf, retry)) {
        say("FAT32_FLUSH_RETRY_FAIL\n");
        return;
    }
    pass("FAT32_FLUSH_RETRY_OK\n");
#else
    if (flush_result == -5) {
        pass("FAT32_FLUSH_IO_ERROR\n");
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
    pass("FAT32_PERSIST_FLUSH_OK\n");
#endif
}
