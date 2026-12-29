/* Exercise allocation failures and retries through the production EL0 vector. */
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"

extern const unsigned char user_start[], user_retry[], user_end[];
__asm__(
    ".pushsection .rodata.mmap_user,\"a\"\n.balign 4\n"
    "user_start:\nmov x1, #8192\nb user_map\n"
    "user_retry:\nmov x1, #4096\n"
    "user_map:\nmov x8, #10\nsvc #0\nmov x8, #0\nsvc #0\nb .\n"
    "user_end:\n.popsection\n");

static int trial(int exhaust_tables)
{
    uint64_t root = rt_arm64_user_as_create();
    if (!root) return 0;
    uint64_t code = root + ARM64_UAS_TABLE_BYTES;
    size_t size = (uintptr_t)user_end - (uintptr_t)user_start;
    uint64_t retry = 0x1000 + (uintptr_t)user_retry - (uintptr_t)user_start;
    arm64_zero_page(code);
    arm64_zero_page(code + 4096);
    __builtin_memcpy((void *)(uintptr_t)code, user_start, size);
    arm64_sync_icache_range(code, size);
    if (!rt_arm64_user_as_map_page(root, 0x1000, code, ARM64_VM_USER) ||
        !rt_arm64_user_as_map_page(root, 0x10000, code + 4096,
            ARM64_VM_USER | ARM64_VM_WRITABLE | ARM64_VM_NO_EXECUTE)) return 0;
    rt_arm64_record_user_handoff(0x1000, 0x10ff0, root);
    if (rt_arm64_probe_recorded_user_handoff() != 1) return 0;

    uint64_t va = 0x20200000 - 4096;
    Arm64UserAsArena *arena = arm64_user_as_find(root);
    if (exhaust_tables) {
        /* The first page fits its existing L3, the second needs a new L3. */
        if (!rt_arm64_user_as_map_page(root, va - 4096, code + 8192,
                ARM64_VM_USER | ARM64_VM_WRITABLE | ARM64_VM_NO_EXECUTE)) return 0;
        arena->next_table = arena->table_end;
    }
    uint64_t capacity = arm64_user_pool_capacity();
    if (capacity < 8192) return 0;
    uint64_t off = exhaust_tables ? 0 : capacity - 4096;
    uint64_t next_table = arena->next_table;
    arm64_user_page_pool_off = off;
    arm64_user_heap_va = va;
    uint64_t sctlr_cur;
    __asm__ volatile("mrs %0, sctlr_el1" : "=r"(sctlr_cur));
    if (!(sctlr_cur & 1ULL)) {
        __asm__ volatile("msr mair_el1, %0\nmsr tcr_el1, %1\ndsb sy\nisb"
            : : "r"(ARM64_MAIR_VALUE), "r"(ARM64_TCR_VALUE) : "memory");
    }
    if ((int64_t)arm64_enter_user_virtual(root, 0x1000, 0x10ff0, ARM64_MAIR_VALUE, ARM64_TCR_VALUE) != -12 ||
        arm64_user_page_pool_off != off || arm64_user_heap_va != va ||
        arena->next_table != next_table ||
        rt_arm64_user_as_translate(root, va) ||
        rt_arm64_user_as_translate(root, va + 4096)) return 0;
    return arm64_enter_user_virtual(root, retry, 0x10ff0, ARM64_MAIR_VALUE, ARM64_TCR_VALUE) == va &&
        arm64_user_page_pool_off == off + 4096 && arm64_user_heap_va == va + 4096 &&
        rt_arm64_user_as_translate(root, va) == ARM64_USER_PAGE_POOL_BASE + off;
}

void spl_start(void)
{
    if (!trial(0)) return;
    serial_puts("ARM64_MMAP_POOL_EXHAUSTION_OK\n");
    if (!trial(1)) return;
    serial_puts("ARM64_MMAP_TABLE_EXHAUSTION_OK\n");
    register uint64_t off __asm__("x0") = 0x84000008U;
    __asm__ volatile("hvc #0" : "+r"(off) : : "memory");
}
