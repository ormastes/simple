/*
 * Simple Seed — Linux CRT (shared x86/x86_64/arm64/riscv)
 *
 * Linux exit via syscall. Works across 32-bit and 64-bit architectures
 * because we use the libc-free inline assembly approach.
 */

#include "../common/crt_common.h"

void __spl_exit(int status) {
#if defined(__x86_64__)
    __asm__ volatile (
        "mov $60, %%rax\n"   /* SYS_exit = 60 (x86_64) */
        "mov %0, %%edi\n"
        "syscall\n"
        :
        : "r" (status)
        : "rax", "rdi"
    );
#elif defined(__i386__)
    __asm__ volatile (
        "mov $1, %%eax\n"    /* SYS_exit = 1 (i386) */
        "mov %0, %%ebx\n"
        "int $0x80\n"
        :
        : "r" (status)
        : "eax", "ebx"
    );
#elif defined(__aarch64__)
    {
        register int x0 __asm__("x0") = status;
        __asm__ volatile (
            "mov x8, #93\n"      /* SYS_exit = 93 (aarch64) */
            "svc #0\n"
            :
            : "r" (x0)
            : "x8"
        );
    }
#elif defined(__riscv)
    {
        register long a0 __asm__("a0") = (long)status;
        __asm__ volatile (
            "li a7, 93\n"        /* SYS_exit = 93 (riscv) */
            "ecall\n"
            :
            : "r" (a0)
            : "a7"
        );
    }
#endif
    __builtin_unreachable();
}
