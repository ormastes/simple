/* Kernel supplies a preopened FD on the user stack. Exercise the production
 * exception vector and VirtIO queue, including one host-injected flush EIO. */
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"
#include "arm64_allow_all_files.h"

extern const unsigned char fs_user_start[], fs_user_end[];
__asm__(
    ".pushsection .rodata.fs_user,\"a\"\n.balign 4\nfs_user_start:\n"
    "ldr x19, [sp]\n"
    "mov x20, #1\nmov x0, x19\nmov x1, #7\nmov x2, #0\nmov x8, #46\nsvc #0\n"
    "cmp x0, #7\nb.ne fs_exit\n"
    /* 17-byte file, only 10 bytes left. Failed writes must preserve offset. */
    "mov x20, #2\nmov x0, x19\nadr x1, patch\nmov x2, #11\nmov x8, #32\nsvc #0\n"
    "cmn x0, #27\nb.ne fs_exit\n"
    "mov x20, #3\nmov x0, x19\nadr x1, patch\nmov x2, #3\nmov x8, #32\nsvc #0\n"
    "cmp x0, #3\nb.ne fs_exit\n"
    "mov x20, #4\nmov x0, x19\nmov x8, #78\nsvc #0\ncmn x0, #5\nb.ne fs_exit\n"
    "mov x20, #5\nmov x0, x19\nmov x8, #78\nsvc #0\ncbnz x0, fs_exit\n"
    "mov x20, #6\nmov x0, x19\nmov x1, #7\nmov x2, #0\nmov x8, #46\nsvc #0\n"
    "cmp x0, #7\nb.ne fs_exit\n"
    "mov x20, #7\nmov x0, x19\nmov x1, sp\nmov x2, #3\nmov x8, #31\nsvc #0\n"
    "cmp x0, #3\nb.ne fs_exit\nldrb w1, [sp]\ncmp w1, #78\nb.ne fs_exit\n"
    /* Ordinary opens stay read-only even with a live grant. Deliberately
     * leave the granted descriptor open to exercise exit revocation. */
    "mov x20, #8\nadr x0, disk_name\nmov x1, #9\nmov x2, #0\nmov x8, #30\nsvc #0\n"
    "cmp x0, x19\nb.le fs_exit\n"
    "mov x20, #9\nadr x1, patch\nmov x2, #3\nmov x8, #32\nsvc #0\n"
    "cmn x0, #30\nb.ne fs_exit\n"
    "mov x20, #0\nfs_exit:\nmov x0, x20\nmov x8, #0\nsvc #0\nb .\n"
    "patch: .ascii \"NEW\"\ndisk_name: .ascii \"/NOTE.TXT\"\n"
    "fs_user_end:\n.popsection\n");

/* The kernel tracks the calling EL0 address space in .Larm64_svc_caller_ttbr0
 * while keeping SCTLR_EL1.{M,C,I} continuously ON under .Lboot_l0. Save and
 * restore that slot without toggling the MMU or clobbering TTBR0_EL1. */
static uint64_t g_preopen_prev_caller_ttbr0;

static void call_as_begin(uint64_t root)
{
    g_preopen_prev_caller_ttbr0 = rt_arm64_set_svc_caller_ttbr0(root);
}

static void call_as_end(void)
{
    (void)rt_arm64_set_svc_caller_ttbr0(g_preopen_prev_caller_ttbr0);
}

static void probe(void)
{
    static const uint8_t key[11] = "NOTE    TXT";
    uint64_t root = rt_arm64_user_as_create();
    uint64_t code = root + ARM64_UAS_TABLE_BYTES;
    uint64_t size = (uintptr_t)fs_user_end - (uintptr_t)fs_user_start;
    if (!root || !size || size > 4096 || simpleos_nvme_init()) return;
    arm64_zero_page(code);
    arm64_zero_page(code + 4096);
    __builtin_memcpy((void *)(uintptr_t)code, fs_user_start, size);
    arm64_sync_icache_range(code, size);
    if (!rt_arm64_user_as_map_page(root, 0x1000, code, ARM64_VM_USER) ||
        !rt_arm64_user_as_map_page(root, 0x10000, code + 4096,
            ARM64_VM_USER | ARM64_VM_WRITABLE | ARM64_VM_NO_EXECUTE)) return;
    rt_arm64_record_user_handoff(0x1000, 0x10ff0, root);
    if (rt_arm64_probe_recorded_user_handoff() != 1) return;
    if (g_simpleos_blk_read_only) {
        if (arm64_preopen_fat32_sector(root, key, TEST_LBA, 17) == -30 &&
            !simpleos_fat32_read_path("/NOTE.TXT", 9) &&
            !memcmp(simpleos_fat32_path_read_buf, "prefix-NEW-suffix", 17))
            serial_puts("READ_ONLY_REBOOT_OK\n");
        return;
    }
    if (arm64_preopen_fat32_sector(root, key, TEST_LBA + 1, 17) != -22 ||
        arm64_preopen_fat32_sector(root, key, TEST_LBA, 18) != -22) return;
    int64_t fd = arm64_preopen_fat32_sector(root, key, TEST_LBA, 17);
    if (fd < 3) {
        serial_puts("GRANT_DENIED_ERRNO=");
        serial_put_dec(-fd);
        serial_puts("\n");
        return;
    }
    uint64_t other = rt_arm64_user_as_create();
    if (!other) return;
    rt_arm64_record_user_handoff(0x1000, 0x10ff0, other);
    call_as_begin(other);
    int64_t bad_sync = arm64_svc_file_sync(fd);
    int64_t bad_close = arm64_svc_file_close(fd);
    int64_t bad_write = arm64_svc_file_write(fd, 0x1000, 3);
    call_as_end();
    if (bad_sync != -9 || bad_close != -9 || bad_write != -9) return;
    rt_arm64_record_user_handoff(0x1000, 0x10ff0, root);
    *(uint64_t *)(uintptr_t)(code + 4096 + 0xff0) = fd;
    uint64_t sctlr_cur;
    __asm__ volatile("mrs %0, sctlr_el1" : "=r"(sctlr_cur));
    if (!(sctlr_cur & 1ULL)) {
        __asm__ volatile("msr mair_el1, %0\nmsr tcr_el1, %1\ndsb sy\nisb"
            : : "r"(ARM64_MAIR_VALUE), "r"(ARM64_TCR_VALUE) : "memory");
    }
    uint64_t failure = arm64_enter_user_virtual(root, 0x1000, 0x10ff0, ARM64_MAIR_VALUE, ARM64_TCR_VALUE);
    if (failure) {
        serial_puts("PREOPEN_FAILURE_STEP=");
        serial_put_dec(failure);
        serial_puts("\n");
    } else {
        if (arm64_preopen_fat32_sector(root, key, TEST_LBA, 17) != fd) return;
        rt_arm64_record_user_handoff(0, 0x10ff0, root);
        uint64_t sctlr_before, ttbr0_before, sctlr_after, ttbr0_after;
        __asm__ volatile("mrs %0, sctlr_el1" : "=r"(sctlr_before));
        __asm__ volatile("mrs %0, ttbr0_el1" : "=r"(ttbr0_before));
        if ((int64_t)rt_arm64_enter_recorded_user_live() >= 0) return;
        rt_arm64_record_user_handoff(0x1000, 0x10ff0, root);
        __asm__ volatile("mrs %0, sctlr_el1" : "=r"(sctlr_after));
        __asm__ volatile("mrs %0, ttbr0_el1" : "=r"(ttbr0_after));
        if (sctlr_after != sctlr_before || ttbr0_after != ttbr0_before) {
            serial_puts("MMU_STATE_DRIFT\n");
            return;
        }
        call_as_begin(root);
        int64_t regrant = arm64_preopen_fat32_sector(root, key, TEST_LBA, 17);
        int64_t closed = arm64_svc_file_close(fd);
        call_as_end();
        if (regrant != fd || closed) return;
        serial_puts("EL0_PREOPEN_FLUSH_RETRY_OK\n");
    }
}

void spl_start(void)
{
    probe();
    register uint64_t psci __asm__("x0") = 0x84000008U;
    __asm__ volatile("hvc #0" : "+r"(psci) : : "memory");
}
