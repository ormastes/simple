/* Exercise the C boot file table through actual EL0 calls, with no disk. */
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"
#include "arm64_allow_all_files.h"

extern const unsigned char fs_user_start[], fs_user_end[];
#define CALL(n) "mov x8, #" #n "\nsvc #0\n"
#define OK(n) CALL(n) "cbnz x0, fs_exit\n"
#define BADFD(n) CALL(n) "cmn x0, #9\nb.ne fs_exit\n"
#define OPEN(mode) "adr x0, name\nmov x1, #5\nmov x2, #" #mode "\n" CALL(30) \
                   "cmp x0, #3\nb.lt fs_exit\n"
#define WRITE(fd) "mov x0, " #fd "\nadr x1, data\nmov x2, #4\n"
#define READ(fd) "mov x0, " #fd "\nmov x1, #0x10000\nmov x2, #4\n"
#define SEEK(fd) "mov x0, " #fd "\nmov x1, #0\nmov x2, #0\n" OK(46)
__asm__(
    ".pushsection .rodata.fd_user,\"a\"\n.balign 4\nfs_user_start:\n"
    "mov x20, #1\n" OPEN(66) "mov x19, x0\n"
    "mov x1, #3\n" CALL(69) "cmp x0, #2\nb.ne fs_exit\n"
#ifdef TEST_OPEN_FLAGS
    "mov x20, #11\n" WRITE(x19) CALL(32) "cmp x0, #4\nb.ne fs_exit\n"
    "adr x0, name\nmov x1, #5\nmov x2, #193\n" CALL(30)
    "cmn x0, #17\nb.ne fs_exit\n"
    /* A shared truncate changes length but not the other open offset. */
    "mov x20, #12\n" OPEN(577) "mov x21, x0\n"
    "mov x0, x19\nmov x1, #0\nmov x2, #1\n" CALL(46)
    "cmp x0, #4\nb.ne fs_exit\n"
    SEEK(x19) READ(x19) OK(31)
    /* Append must use current EOF on every write, even after a seek. */
    "mov x20, #13\n" OPEN(1025) "mov x22, x0\n"
    WRITE(x21) "mov x2, #1\n" CALL(32) "cmp x0, #1\nb.ne fs_exit\n"
    SEEK(x22) WRITE(x22) "add x1, x1, #1\nmov x2, #1\n" CALL(32)
    "cmp x0, #1\nb.ne fs_exit\n"
    "mov x20, #14\n" READ(x19) CALL(31) "cmp x0, #2\nb.ne fs_exit\n"
    "mov x9, #0x10000\nldrh w10, [x9]\nmov w11, #0x4241\ncmp w10, w11\nb.ne fs_exit\n"
    "mov x0, x22\n" OK(33) "mov x0, x21\n" OK(33) "mov x0, x19\n" OK(33)
#else
    "mov x20, #2\n" OPEN(0) "mov x21, x0\n"
    WRITE(x21) BADFD(32)
    "mov x0, x21\nmov x1, #1\n" BADFD(43)
    "mov x20, #3\n" WRITE(x19) CALL(32) "cmp x0, #4\nb.ne fs_exit\n"
    /* A previously opened reader must observe growth. */
    READ(x21) CALL(31) "cmp x0, #4\nb.ne fs_exit\n"
    "mov x20, #4\nmov x0, x19\nmov x1, #1\n" OK(43)
    "mov x0, x19\nmov x1, #4\n" OK(43)
    SEEK(x21) READ(x21) CALL(31) "cmp x0, #4\nb.ne fs_exit\n"
    "mov x9, #0x10000\nldr w10, [x9]\ncmp w10, #65\nb.ne fs_exit\n"
    /* Oversized descriptors and offsets must not alias valid ones. */
    "mov x20, #5\nmov x0, #0x100000000\nadd x0, x0, x19\n" BADFD(33)
    "mov x0, x19\nmov x1, #0x100000000\nmov x2, #0\n" CALL(46)
    "cmn x0, #75\nb.ne fs_exit\n"
    "mov x0, x19\nmov x1, #0\nmov x2, #1\n" CALL(46)
    "cmp x0, #4\nb.ne fs_exit\n"
    /* Remove and recreate the name while both old descriptors remain open. */
    "mov x20, #6\nadr x0, name\nmov x1, #5\n" OK(39)
    OPEN(65) "mov x22, x0\n" READ(x22) BADFD(31)
    WRITE(x22) CALL(32) "cmp x0, #4\nb.ne fs_exit\n"
    "mov x20, #7\n" SEEK(x21) READ(x21) CALL(31)
    "cmp x0, #4\nb.ne fs_exit\nmov x9, #0x10000\nldr w10, [x9]\n"
    "cmp w10, #65\nb.ne fs_exit\n"
    "mov x20, #8\nmov x0, x21\n" OK(33) "mov x0, x19\n" OK(33)
    "mov x0, x22\n" OK(33)
#endif
    "mov x20, #0\nfs_exit:\nmov x0, x20\n" CALL(0) "b .\n"
    "name: .ascii \"/TEMP\"\ndata: .ascii \"ABCD\"\n"
    "fs_user_end:\n.popsection\n");
void spl_start(void)
{
    uint64_t root = rt_arm64_user_as_create();
    uint64_t code = root + ARM64_UAS_TABLE_BYTES;
    uint64_t size = (uintptr_t)fs_user_end - (uintptr_t)fs_user_start;
    if (!root || !size || size > 4096) return;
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
#ifndef TEST_OPEN_FLAGS
    if (g_svc_ram_files[0].used || svc_ram_find("/TEMP") != 1) failure = failure ? failure : 9;
#endif
    if (failure) {
        serial_puts("EL0_RAM_FD_FAILURE_STEP=");
        serial_put_dec(failure);
        serial_puts("\n");
    } else {
        serial_puts("EL0_RAM_FD_OK\n");
    }
    register uint64_t psci __asm__("x0") = 0x84000008U;
    __asm__ volatile("hvc #0" : "+r"(psci) : : "memory");
}
