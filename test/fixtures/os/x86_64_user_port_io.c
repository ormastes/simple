/* A ring-3 program has no I/O port and no interrupt flag, whatever RFLAGS its
 * launcher asked for. Real ring-3 code through the real entry and SYSCALL
 * paths, with every one of the 65536 ports tried.
 *
 * A refused instruction faults; crt0's handler then resumes two bytes on with
 * RAX = 3, so each probe is one byte plus a nop and looks at RAX.
 *
 * The program runs at USER_BASE and then from a page inside the kernel image:
 * its address must not bring it back from a system call in ring 0.
 *
 * One of its calls is served by kernel code that makes system calls too: the
 * program must come back from it all the same.
 *
 * Built twice, like x86_64_bare_exec_file_permission.c: with -DUSER_PROGRAM as
 * the flat user image, then as the kernel that embeds it. */
#define USER_BASE  0x8000000000ull           /* PML4[1]: nothing of the kernel */
#define USER_STACK (USER_BASE + 0x10000)

#ifdef USER_PROGRAM
typedef unsigned long u64;
#define UNTOUCHED 0x5500ul
#define REFUSED 3ul
static u64 sys(u64 n, u64 a)
{
    u64 r;
    __asm__ volatile("syscall" : "=a"(r), "+D"(a) : "a"(n)
        : "rcx", "rdx", "rsi", "r8", "r9", "r10", "r11", "memory");
    return r;
}
#define PROBE(insn, port) ({ u64 r_; \
    __asm__ volatile(insn "\n nop" : "=a"(r_) : "a"(UNTOUCHED), "d"((u64)(port)) : "memory", "cc"); r_; })
#define LOAD(p) ({ u64 r_; \
    __asm__ volatile("movb (%%rdx),%%al" : "=a"(r_) : "a"(UNTOUCHED), "d"((u64)(p)) : "memory"); r_; })
/* The exit status is the line that failed. */
#define IS(expr, want) do { if ((expr) != (want)) sys(0, __LINE__); } while (0)

static void privileged(void)
{
    u64 flags;
    __asm__ volatile("pushfq\n popq %0" : "=r"(flags));
    IS(flags & 0x47300, 0);                        /* AC, NT, IOPL, IF, TF */
    IS(PROBE("cli", 0), REFUSED);
    IS(PROBE("sti", 0), REFUSED);
    IS(PROBE("hlt", 0), REFUSED);
    IS(PROBE("outb %%al,%%dx", 0x3f8), REFUSED);   /* COM1 */
    IS(PROBE("outb %%al,%%dx", 0x80), REFUSED);
    IS(PROBE("inl %%dx,%%eax", 0xcf8), REFUSED);   /* PCI configuration */
    /* POPF drops the two IOPL bits and IF silently. */
    __asm__ volatile("pushq $0x3202\n popfq\n pushfq\n popq %0" : "=r"(flags) : : "cc");
    IS(flags & 0x3200, 0);
    IS(PROBE("cli", 0), REFUSED);
}

__attribute__((section(".text.start"), noreturn)) void start(void)
{
    u64 open = 0;
    IS(PROBE("nop", 0), UNTOUCHED);                /* the probe itself is quiet */
    for (u64 port = 0; port < 0x10000; port++)
        if (PROBE("inb %%dx,%%al", port) != REFUSED) open++;
    if (open) sys(0, 100000 + open);
    IS(LOAD(0x100000), REFUSED);                   /* the kernel image */
    privileged();
    sys(60, '.');                                  /* and after a SYSRET */
    privileged();
    u64 before, after;
    __asm__ volatile("movq %%rsp,%0" : "=r"(before));
    IS(sys(1, 7), 1007);                           /* the kernel calls itself */
    __asm__ volatile("movq %%rsp,%0" : "=r"(after));
    IS(after, before);
    privileged();
    sys(0, 0);
    for (;;) ;
}
#else
#define rt_syscall_dispatch kernel_dispatch
#include "../../../examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c"
#undef rt_syscall_dispatch

extern int64_t rt_x86_enter_user_first(uint64_t rip, uint64_t rsp, uint64_t cs,
    uint64_t ss, uint64_t rflags, uint64_t cr3);
extern const unsigned char user_begin[], user_end[];
__asm__(".pushsection .rodata.user,\"a\"\nuser_begin: .incbin \"" USER_IMAGE "\"\nuser_end:\n.popsection\n");

#define PAGE __attribute__((aligned(4096)))
typedef uint64_t table[512];
static PAGE table pml4, pdpt, pd, pt, low_pdpt, low_pd, low_pt;
static PAGE uint8_t code[4096], stack[4096];
#define PA(p) ((uint64_t)(uintptr_t)(p))

/* Give the program its code and stack at their own addresses in the image. */
static void open_image_pages(void)
{
    uint64_t mask = 0x000ffffffffff000ull, at = PA(code), base = at & ~0x1fffffull;
    memcpy(low_pdpt, (void *)(uintptr_t)(pml4[0] & mask), 4096);
    memcpy(low_pd, (void *)(uintptr_t)(low_pdpt[at >> 30] & mask), 4096);
    for (int i = 0; i < 512; i++) low_pt[i] = (base + i * 4096ull) | 3;
    low_pt[(at >> 12) & 511] |= 4;
    low_pt[(PA(stack) >> 12) & 511] |= 4;
    low_pd[(at >> 21) & 511] = PA(low_pt) | 7;
    low_pdpt[at >> 30] = PA(low_pd) | 7;
    pml4[0] = PA(low_pdpt) | 7;
}

static int64_t run(uint64_t rflags, int in_image)
{
    uint64_t root;
    __asm__ __volatile__("mov %%cr3,%0" : "=r"(root));
    memcpy(code, user_begin, (uint64_t)(user_end - user_begin));
    memcpy(pml4, (void *)(uintptr_t)(root & 0x000ffffffffff000ull), 4096);
    pml4[1] = PA(pdpt) | 7;
    pdpt[0] = PA(pd) | 7;
    pd[0] = PA(pt) | 7;
    pt[0] = PA(code) | 5;
    pt[0x10] = PA(stack) | 7;
    if (in_image) {
        if ((PA(code) ^ PA(stack)) >> 21) return 9004;
        open_image_pages();
    }
    if (rt_x86_exec_token_install(1, 1, PA(pml4)) != 1) return 9001;
    rt_x86_enter_user_first(in_image ? PA(code) : USER_BASE,
        (in_image ? PA(stack) : USER_STACK) + 0xff0, 0x2B, 0x23, rflags, PA(pml4));
    int64_t rc = -1;
    if (rt_x86_exec_token_take_result_v2(1, 1, PA(pml4), &rc) != 1) return 9002;
    return rc;
}

/* Call 1 makes a system call itself, which makes one more. Each must return to
 * its own caller, and the kernel must know at every level who called. */
int64_t rt_syscall_dispatch(uint64_t num, uint64_t a0, uint64_t a1, uint64_t a2,
                            uint64_t a3, uint64_t a4, uint64_t a5)
{
    if (num != 1) return kernel_dispatch(num, a0, a1, a2, a3, a4, a5);
    int64_t from_kernel = a0 != 7;
    if (rt_x86_syscall_caller_is_kernel() != from_kernel) return -1;
    if (a0 == 9) return a1 == 1 && a2 == 2 && a3 == 3 && a4 == 4 ? 1000 : -2;
    int64_t inner = rt_x86_syscall(1, a0 + 1, 1, 2, 3, 4);
    if (rt_x86_syscall_caller_is_kernel() != from_kernel) return -3;
    return inner < 0 ? inner : inner + (a0 == 7 ? 7 : 0);
}

void spl_start(void)
{
    rt_x86_install_syscall_entry_raw();
    /* Twice: the kernel must be intact after 65536 faults. */
    int64_t rc = rt_read_msr(0xC0000084u) == 0x47700u ? run(LAUNCH_RFLAGS, 0) : 9003;
    /* The kernel's own calls with no program's call around them. */
    if (!rc && rt_x86_syscall(1, 8, 0, 0, 0, 0) != 1000) rc = 9005;
    if (!rc && rt_x86_syscall_caller_is_kernel()) rc = 9006;
    if (!rc) rc = run(LAUNCH_RFLAGS, 0);
    if (!rc && (rc = run(LAUNCH_RFLAGS, 1))) serial_puts("IN_KERNEL_IMAGE ");
    serial_puts(rc ? "USER_PORT_IO_FAIL status=" : "USER_PORT_IO_OK rc=");
    serial_put_dec(rc);
    serial_puts("\r\n");
    __asm__ __volatile__("outw %0,%1" : : "a"((uint16_t)0x2000), "Nd"((uint16_t)0x604)); /* ACPI off */
    for (;;) __asm__ __volatile__("cli; hlt");
}
#endif
