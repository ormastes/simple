/* Real EL0 file calls via the production vector table. The fixture supplies
 * the user image and consumes its exit status, never installs descriptors. */
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"
#include "arm64_allow_all_files.h"

extern const unsigned char fs_user_start[], fs_user_end[];
__asm__(
    ".pushsection .rodata.fs_user,\"a\"\n"
    ".balign 4\n"
    "fs_user_start:\n"
    /* Open the FAT32 file and require EROFS on sync. */
    "mov x20, #1\n"
    "adr x0, disk_name\nmov x1, #9\nmov x2, #0\nmov x8, #30\nsvc #0\n"
    "cmp x0, #3\nb.lt fs_exit\nmov x19, x0\n"
    "mov x20, #2\nmov x8, #78\nsvc #0\ncmn x0, #30\nb.ne fs_exit\n"
    "mov x20, #3\nmov x0, x19\nmov x8, #33\nsvc #0\ncbnz x0, fs_exit\n"
    /* Reuse the slot for a RAM file, write one byte, then require EOPNOTSUPP. */
    "mov x20, #4\nadr x0, ram_name\nmov x1, #8\nmov x2, #66\nmov x8, #30\nsvc #0\n"
    "cmp x0, x19\nb.ne fs_exit\n"
    "mov x20, #5\nadr x1, ram_name\nmov x2, #1\nmov x8, #32\nsvc #0\n"
    "cmp x0, #1\nb.ne fs_exit\n"
    "mov x20, #6\nmov x0, x19\nmov x8, #78\nsvc #0\ncmn x0, #95\nb.ne fs_exit\n"
    /* A high-bit alias must be rejected before conversion to i32. */
    "mov x20, #7\nmov x0, #0x100000000\nadd x0, x0, x19\nmov x8, #78\nsvc #0\n"
    "cmn x0, #9\nb.ne fs_exit\n"
    "mov x20, #8\nmov x0, x19\nmov x8, #33\nsvc #0\ncbnz x0, fs_exit\n"
    "mov x20, #0\n"
    "fs_exit:\nmov x0, x20\nmov x8, #0\nsvc #0\nb .\n"
    "disk_name: .ascii \"/SYNC.TXT\"\n"
    "ram_name: .ascii \"/RAM.TXT\"\n"
    "fs_user_end:\n.popsection\n");

void spl_start(void)
{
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
    uint64_t sctlr_cur;
    __asm__ volatile("mrs %0, sctlr_el1" : "=r"(sctlr_cur));
    if (!(sctlr_cur & 1ULL)) {
        __asm__ volatile("msr mair_el1, %0\nmsr tcr_el1, %1\ndsb sy\nisb"
            : : "r"(ARM64_MAIR_VALUE), "r"(ARM64_TCR_VALUE) : "memory");
    }
    uint64_t failure = arm64_enter_user_virtual(root, 0x1000, 0x10ff0, ARM64_MAIR_VALUE, ARM64_TCR_VALUE);
    if (failure) {
        serial_puts("EL0_FSYNC_FAILURE_STEP=");
        serial_put_dec(failure);
        serial_puts("\n");
    } else {
        serial_puts("EL0_FSYNC_REJECTIONS_OK\n");
    }
    register uint64_t psci __asm__("x0") = 0x84000008U;
    __asm__ volatile("hvc #0" : "+r"(psci) : : "memory");
}
