/* Exercise descriptor-local flags through the production EL0 SVC vector. */
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"
#include "arm64_allow_all_files.h"

extern const unsigned char user_start[], user_end[];
#define OPEN_FILE "adr x0, path\nmov x1, #8\nmov x8, #30\nsvc #0\n"
#define FCNTL(fd, cmd, arg, result) \
    "mov x0, " fd "\nmov x1, #" cmd "\nmov x2, #" arg "\nmov x8, #69\nsvc #0\n" \
    "cmp x0, #" result "\nb.ne exit_user\n"
__asm__(
    ".pushsection .rodata.fd_user,\"a\"\n.balign 4\nuser_start:\n"
    "mov x20, #1\nmov x2, #66\nmovk x2, #8, lsl #16\n" OPEN_FILE
    "cmp x0, #3\nb.lt exit_user\nmov x19, x0\n"
    "mov x20, #2\n" FCNTL("x19", "1", "0", "1")
    "mov x20, #3\n" FCNTL("x19", "3", "0", "2")
    "mov x20, #4\nmov x2, #2\n" OPEN_FILE
    "cmp x0, x19\nb.le exit_user\nmov x21, x0\n"
    "mov x20, #5\n" FCNTL("x21", "1", "0", "0")
    "mov x20, #6\n" FCNTL("x19", "2", "0", "0") FCNTL("x19", "1", "0", "0")
    "mov x20, #7\n" FCNTL("x19", "2", "1", "0") FCNTL("x19", "1", "0", "1")
    "mov x20, #8\n" FCNTL("x21", "1", "0", "0")
    "mov x20, #9\nmov x0, x19\nmov x8, #33\nsvc #0\ncbnz x0, exit_user\n"
    "mov x20, #10\nmov x2, #2\n" OPEN_FILE
    "cmp x0, x19\nb.ne exit_user\n" FCNTL("x19", "1", "0", "0")
    "mov x20, #0\nexit_user:\nmov x0, x20\nmov x8, #0\nsvc #0\nb .\n"
    "path: .ascii \"/RAM.TXT\"\nuser_end:\n.popsection\n");

void spl_start(void)
{
    uint64_t root = rt_arm64_user_as_create();
    if (!root) return;
    uint64_t code = root + ARM64_UAS_TABLE_BYTES;
    size_t size = (uintptr_t)user_end - (uintptr_t)user_start;
    arm64_zero_page(code);
    arm64_zero_page(code + 4096);
    __builtin_memcpy((void *)(uintptr_t)code, user_start, size);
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
    uint64_t step = arm64_enter_user_virtual(root, 0x1000, 0x10ff0, ARM64_MAIR_VALUE, ARM64_TCR_VALUE);
    if (step) {
        serial_puts("ARM64_FD_FLAGS_FAILED_STEP=");
        serial_put_dec(step);
        serial_puts("\n");
    } else {
        serial_puts("ARM64_FD_FLAGS_OK\n");
    }
    register uint64_t off __asm__("x0") = 0x84000008U;
    __asm__ volatile("hvc #0" : "+r"(off) : : "memory");
}
