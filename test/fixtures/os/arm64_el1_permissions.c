/* Verify the tables installed for a real EL0 round-trip, not ELF flags. */
#define rt_arm64_handle_user_svc real_user_svc
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"
#undef rt_arm64_handle_user_svc

/* A system call may use any vector register and must run with default FP settings. */
static int svc_fpcr_dirty;
static uint64_t svc_depth, nested_status = 99;
static uint64_t run_nested_program(void);
uint64_t rt_arm64_handle_user_svc(uint64_t id, uint64_t a0, uint64_t a1, uint64_t a2,
    uint64_t a3, uint64_t a4, uint64_t elr, uint64_t esr)
{
    /* The first system call runs the same program again before it returns. */
    if (id == 80 && svc_depth++ == 0) nested_status = run_nested_program();
    uint64_t fpcr, result = real_user_svc(id, a0, a1, a2, a3, a4, elr, esr);
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (fpcr) svc_fpcr_dirty = 1;
    __asm__ volatile(".irp r,0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n"
        "movi v\\r\\().16b, #0xa5\n.endr\nmsr fpsr, %0" : : "r"(0x1fUL) :
        "v0","v1","v2","v3","v4","v5","v6","v7","v16","v17","v18","v19","v20","v21","v22","v23",
        "v24","v25","v26","v27","v28","v29","v30","v31");
    return result;
}

extern const unsigned char user_begin[], user_end[];
__asm__(
    ".pushsection .rodata.user,\"a\"\n.balign 4\n"
    "user_begin:\n"
    /* No kernel value may survive into EL0. */
    ".irp r,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30\n"
    "orr x0, x0, x\\r\n.endr\n"
    ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n"
    "umaxv s0, v\\r\\().4s\nfmov w1, s0\norr x0, x0, x1\n.endr\n"
    "mrs x1, fpcr\norr x0, x0, x1\nmrs x1, fpsr\norr x0, x0, x1\n"
    "mrs x1, tpidr_el0\norr x0, x0, x1\n"
    "cbz x0, 1f\nmov x0, #2\nmov x8, #0\nsvc #0\nb .\n1:\n"
    /* v0-v31, FPCR, FPSR and the stack and thread pointers must survive a
     * system call, even one that runs another program. */
    "sub sp, sp, #64\nmov x20, sp\nmsr tpidr_el0, x20\n"
    ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\nmovi v\\r\\().16b, #(\\r + 1)\n.endr\n"
    "mov x9, #0x400000\nmsr fpcr, x9\nmov x9, #1\nmsr fpsr, x9\n"
    "mov x8, #80\nsvc #0\n"  /* DevEnumerate: expected -1 */
    "cmn x0, #1\ncset x0, ne\ncbnz x0, 2f\n"
    "mrs x9, fpcr\neor x13, x9, #0x400000\n"
    "mov x9, sp\neor x9, x9, x20\norr x13, x13, x9\n"
    "mrs x9, tpidr_el0\neor x9, x9, x20\norr x13, x13, x9\n"
    "mrs x9, fpsr\neor x9, x9, #1\norr x13, x13, x9\n"
    "mov x12, #0x0101010101010101\n"
    ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\nmov x11, #(\\r + 1)\nmul x11, x11, x12\n"
    "mov x9, v\\r\\().d[0]\neor x9, x9, x11\norr x13, x13, x9\n"
    "mov x9, v\\r\\().d[1]\neor x9, x9, x11\norr x13, x13, x9\n.endr\n"
    "cbz x13, 2f\nmov x0, #3\n"
    /* Leave different pointers behind, so an outer program notices if they stay. */
    "2:\nsub sp, sp, #64\nmsr tpidr_el0, xzr\nmov x8, #0\nsvc #0\nb .\n"
    "user_end:\n.popsection\n");

/* call_checked(root, entry, sp, mair, tcr, enter): call enter with known values in
 * x29 and d8-d15, which it must preserve. Returns its result, plus 256 if not. */
extern uint64_t call_checked(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, void *);
__asm__(
    ".pushsection .text.call_checked,\"ax\"\n.balign 4\ncall_checked:\n"
    "stp x29, x30, [sp, #-80]!\n"
    "stp d8, d9, [sp, #16]\nstp d10, d11, [sp, #32]\n"
    "stp d12, d13, [sp, #48]\nstp d14, d15, [sp, #64]\n"
    ".irp r,8,9,10,11,12,13,14,15\nfmov d\\r, #\\r\n.endr\n"
    "mov x29, #29\nblr x5\n"
    "sub x9, x29, #29\n"
    ".irp r,8,9,10,11,12,13,14,15\nfmov d0, #\\r\nfmov x10, d0\nfmov x11, d\\r\n"
    "eor x10, x10, x11\norr x9, x9, x10\n.endr\n"
    "cbz x9, 1f\norr x0, x0, #256\n1:\n"
    "ldp d8, d9, [sp, #16]\nldp d10, d11, [sp, #32]\n"
    "ldp d12, d13, [sp, #48]\nldp d14, d15, [sp, #64]\n"
    "ldp x29, x30, [sp], #80\nret\n.popsection\n");

static volatile uint64_t initialized = 1;
static const uint64_t ro_marker __attribute__((section(".simple.sandbox.probe"))) = 7;

static int page(uint64_t root, uint64_t va, uint64_t pa, unsigned ap, int pxn, int uxn)
{
    uint64_t table = root;
    for (int shift = 39; shift >= 12; shift -= 9) {
        uint64_t pte = ((volatile uint64_t *)(uintptr_t)table)[(va >> shift) & 511];
        if ((pte & 3) != 3) return 0;
        table = pte & ARM64_PTE_OUTPUT_MASK;
        if (shift == 12)
            return table == (pa & ~4095ULL) && ((pte >> 6) & 3) == ap &&
                ((pte >> 53) & 1) == (unsigned)pxn && ((pte >> 54) & 1) == (unsigned)uxn;
    }
    return 0;
}

static uint64_t test_root;
#define USE_STACK(n) volatile char pad[n]; pad[0] = 0; __asm__ volatile("" : : "r"(pad) : "memory")
static __attribute__((noinline)) int probe_deep_in_stack(void)
{
    USE_STACK(16384);
    return rt_arm64_probe_recorded_user_handoff() == 1 && pad[0] == 0;
}

/* Prepare far below the stack pointer that enters the program: every stack
 * page must be mapped, not only those near the preparing call. */
static __attribute__((noinline)) uint64_t run_nested_program(void)
{
    USE_STACK(16384);
    rt_arm64_record_user_handoff(0x1000, 0x10ff0, test_root);
    if (!probe_deep_in_stack()) return 98;
    return arm64_enter_user_virtual(test_root, 0x1000, 0x10ff0, ARM64_MAIR_VALUE, ARM64_TCR_VALUE);
}

void spl_start(void)
{
    uint64_t root = rt_arm64_user_as_create();
    uint64_t code = root + ARM64_UAS_TABLE_BYTES;
    size_t size = (uintptr_t)user_end - (uintptr_t)user_begin;
    if (!root || !size || size > 4096) return;
    arm64_zero_page(code);
    arm64_zero_page(code + 4096);
    __builtin_memcpy((void *)(uintptr_t)code, user_begin, size);
    arm64_sync_icache_range(code, size);
    if (!rt_arm64_user_as_map_page(root, 0x1000, code, ARM64_VM_USER) ||
        !rt_arm64_user_as_map_page(root, 0x10000, code + 4096,
            ARM64_VM_USER | ARM64_VM_WRITABLE | ARM64_VM_NO_EXECUTE)) return;
    test_root = root;
    rt_arm64_record_user_handoff(0x1000, 0x10ff0, root);
    if (rt_arm64_probe_recorded_user_handoff() != 1) return;
    uint64_t start = (uintptr_t)_start, ro = (uintptr_t)__arm64_rodata_start;
    uint64_t data = (uintptr_t)__arm64_data_start, end = (uintptr_t)_sbss;
    if ((uintptr_t)_vectors < start || (uintptr_t)_vectors >= ro ||
        (uintptr_t)&ro_marker < ro || (uintptr_t)&ro_marker >= data ||
        (uintptr_t)&initialized < data || (uintptr_t)&initialized >= end) return;
    for (uint64_t va = start; va < end; va += 4096)
        if (!page(root, va, va, va < data ? 2 : 0, va >= ro, 1)) return;
    uint64_t stack = (uintptr_t)_stack_top - 1;
    if (!page(root, stack, stack, 0, 1, 1) ||
        !page(root, 0x09000000, 0x09000000, 0, 1, 1) ||
        !page(root, 0x1000, code, 3, 1, 0) ||
        !page(root, 0x10000, code + 4096, 1, 1, 1)) return;
    serial_puts("EL1_WINDOW_PTES_OK\n");
    uint64_t sctlr_cur;
    __asm__ volatile("mrs %0, sctlr_el1" : "=r"(sctlr_cur));
    if (!(sctlr_cur & 1ULL)) {
        __asm__ volatile("msr mair_el1, %0\nmsr tcr_el1, %1\ndsb sy\nisb"
            : : "r"(ARM64_MAIR_VALUE), "r"(ARM64_TCR_VALUE) : "memory");
    }
    /* Leave recognizable values behind for the user program to find. */
#define DIRTY_VECTORS __asm__ volatile("movi v7.16b, #0x5a\nmovi v31.16b, #0x5a" : : : "v7", "v31")
    DIRTY_VECTORS;
    uint64_t ttbr, tcr, sctlr, daif, ttbr1, tcr1, sctlr1, daif1;
    __asm__ volatile("msr daifclr, #1\nmsr fpsr, %0\nmsr tpidr_el0, %0" : : "r"(0x1fUL));
#define KERNEL_STATE(a, b, c, d) __asm__ volatile("mrs %0, ttbr0_el1\nmrs %1, tcr_el1\n" \
        "mrs %2, sctlr_el1\nmrs %3, daif" : "=r"(a), "=r"(b), "=r"(c), "=r"(d))
    KERNEL_STATE(ttbr, tcr, sctlr, daif);
    uint64_t status = call_checked(root, 0x1000, 0x10ff0, ARM64_MAIR_VALUE, ARM64_TCR_VALUE, (void *)arm64_enter_user_virtual);
    KERNEL_STATE(ttbr1, tcr1, sctlr1, daif1);
    if (status) {
        serial_puts(status & 256 ? "EL0_CALLEE_SAVED_LOST\n" :
            status == 2 ? "EL0_REGISTER_LEAK\n" :
            status == 3 ? "EL0_STATE_LOST\n" : "EL0_SYSCALL_RETURN_BAD\n");
        return;
    }
    if (nested_status) {
        serial_puts("EL0_NESTED_PROGRAM_FAILED\n");
        return;
    }
    if (ttbr != ttbr1 || tcr != tcr1 || sctlr != sctlr1 || daif != daif1) {
        serial_puts("EL1_STATE_NOT_RESTORED\n");
        return;
    }
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (fpcr || svc_fpcr_dirty) {
        serial_puts("EL0_FPCR_REACHED_KERNEL\n");
        return;
    }
    serial_puts("EL0_REGISTERS_CLEAR_OK\n");
    /* Exercise both ends without filling a 1 GiB pool. */
    if (root < (uintptr_t)_kernel_end || root % ARM64_UAS_REGION_SIZE ||
        (uintptr_t)__arm64_ram_end != EXPECTED_RAM_END) return;
    for (unsigned i = 1; i < ARM64_UAS_MAX_SPACES; ++i)
        if (rt_arm64_user_as_create() != root + i * ARM64_UAS_REGION_SIZE) return;
    if (rt_arm64_user_as_create()) return;
    uint64_t first = arm64_user_page_alloc();
    if (first != root + ARM64_UAS_MAX_SPACES * ARM64_UAS_REGION_SIZE ||
        first >= EXPECTED_RAM_END) return;
    uint64_t bytes = EXPECTED_RAM_END - first;
    if (bytes > 0x40000000ULL) bytes = 0x40000000ULL;
    arm64_user_page_pool_off = bytes - 4096;
    if (arm64_user_page_alloc() != first + bytes - 4096 ||
        arm64_user_page_alloc() || arm64_user_page_pool_off != bytes) return;
    serial_puts("EL1_ARENA_BOUNDS_OK\n");
    serial_puts("EL1_WINDOW_RETURN_OK\n");
    register uint64_t off __asm__("x0") = 0x84000008U;
    __asm__ volatile("hvc #0" : "+r"(off) : : "memory");
}
