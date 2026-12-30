/* A program may touch only the files its permissions allow, and only through
 * descriptors it opened itself. Runs two real EL0 programs, with no disk. */
#include "../../../examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c"

/* Stands in for the Simple permission owner. /OK is writable, /RO is readable,
 * everything else is refused. "AS/OK" is a relative name for /OK/A: the caller
 * must use the path it gets back, not the one the program passed. */
static __typeof__(g_svc_fds[0]) left_open;
#ifndef NO_OWNER
int64_t spl_shim_file_path_authorize(uint64_t operation, uint64_t user_path, uint64_t len, uint64_t flags,
    uint64_t out, uint64_t cap)
{
    char *path = (char *)(uintptr_t)out;
    if (svc_copy_path(user_path, len, path, cap) < 0) return -14;
    if (!__builtin_strcmp(path, "AS/OK")) __builtin_memcpy(path, "/OK/A", 6);
    if (operation == 39 && !__builtin_strcmp(path, "/OK/Z")) {
        left_open = g_svc_fds[3];
        /* As if a nested launch had been prepared: exit must not trust this. */
        arm64_recorded_user_root = 0x1000;
    }
    if (operation == 34) { /* stat: also the way to a granted file, else "no such file" */
        if (!__builtin_strncmp(path, "/OK/", 4) || !__builtin_strncmp(path, "/RO/", 4) ||
            !__builtin_strcmp(path, "/")) return (int64_t)len;
        __builtin_strcpy(path, "/OK/A");
        return -2;
    }
    if (!__builtin_strncmp(path, "/OK/", 4) ||
        (!__builtin_strncmp(path, "/RO/", 4) && operation == 30 && !(flags & (SVC_O_ACCMODE | SVC_O_CREAT))))
        return (int64_t)len;
    __builtin_strcpy(path, "/OK/A"); /* a refused caller must not use this */
    return -1;
}
#endif

#define CALL(n) "mov x8, #" #n "\nsvc #0\n"
#define STEP(n) "mov x20, #" #n "\n"
#define EXPECT(cond) "b." cond " 1f\nmov x0, x20\n" CALL(0) "b .\n1:\n"
#define REFUSED "cmn x0, #1\n" EXPECT("eq")
#define DONE "cmp x0, #0\n" EXPECT("eq")
#define OPEN(name, flags) "adr x0, " #name "\nmov x1, #5\nmov x2, #" #flags "\n" CALL(30)
#define UNLINK(name) "adr x0, " #name "\nmov x1, #5\n" CALL(39)
#define RENAME(old, new) "adr x0, " #old "\nmov x1, #5\nadr x2, " #new "\nmov x3, #5\n" CALL(44)
#define STAT(name, len) "adr x0, " #name "\nmov x1, #" #len "\nmov x2, #0x10000\nmov x3, #0\n" CALL(34)
#define HIDDEN "cmn x0, #2\n" EXPECT("eq")
#define IO(fd, n) "mov x0, " fd "\nmov x1, #0x10000\nmov x2, #4\n" CALL(n)
#define NAMES "ok_a: .ascii \"/OK/A\"\nok_b: .ascii \"/OK/B\"\nok_z: .ascii \"/OK/Z\"\n" \
    "ro_f: .ascii \"/RO/F\"\nno_s: .ascii \"/NO/S\"\nno_n: .ascii \"/NO/N\"\nalias: .ascii \"AS/OK\"\nslash: .ascii \"/\"\n"
extern const unsigned char first_begin[], first_end[], second_begin[], second_end[];
extern const unsigned char unowned_begin[], unowned_end[];
__asm__(
    ".pushsection .rodata.user,\"a\"\n.balign 4\nfirst_begin:\n"
    STEP(1) OPEN(ok_a, 66) "cmp x0, #3\n" EXPECT("eq") IO("#3", 32) "cmp x0, #4\n" EXPECT("eq")
    STEP(2) OPEN(no_s, 0) REFUSED OPEN(no_s, 1) REFUSED
    STEP(3) OPEN(no_n, 66) REFUSED OPEN(no_n, 0) REFUSED
    STEP(4) OPEN(no_s, 577) REFUSED              /* must not truncate it either */
    STEP(5) OPEN(alias, 0) "cmp x0, #4\n" EXPECT("eq") IO("#4", 31) "cmp x0, #4\n" EXPECT("eq")
    /* A refused file and a missing one must look the same. */
    STEP(13) STAT(no_s, 5) HIDDEN STAT(no_n, 5) HIDDEN
    STEP(14) STAT(ro_f, 5) DONE STAT(slash, 1) DONE
    STEP(15) STAT(alias, 5) DONE "mov x1, #0x10000\nldr w1, [x1, #48]\ncmp w1, #4\n" EXPECT("eq")
    STEP(6) UNLINK(no_s) REFUSED
    STEP(7) RENAME(ok_a, no_s) REFUSED RENAME(no_s, ok_b) REFUSED
    STEP(8) OPEN(ro_f, 0) "cmp x0, #5\n" EXPECT("eq")
    STEP(9) OPEN(ro_f, 2) REFUSED OPEN(ro_f, 64) REFUSED UNLINK(ro_f) REFUSED
    STEP(10) RENAME(ro_f, ok_b) REFUSED RENAME(ok_a, ro_f) REFUSED
    STEP(11) RENAME(alias, ok_b) DONE OPEN(ok_b, 0) "cmp x0, #6\n" EXPECT("eq")
    STEP(12) OPEN(ok_z, 66) "cmp x0, #7\n" EXPECT("eq") UNLINK(ok_z) DONE
    /* Exit with every descriptor still open. */
    "mov x0, #0\n" CALL(0) "b .\n" NAMES "first_end:\n"
    ".balign 4\nsecond_begin:\n"
    /* Descriptor 9 still belongs to the first program. */
    STEP(20) IO("#9", 31) "cmn x0, #9\n" EXPECT("eq") IO("#9", 32) "cmn x0, #9\n" EXPECT("eq")
    STEP(21) "mov x0, #9\nmov x1, #0\n" CALL(43) "cmn x0, #9\n" EXPECT("eq")
    STEP(22) "mov x0, #9\n" CALL(33) "cmn x0, #9\n" EXPECT("eq")
    "mov x0, #0\n" CALL(0) "b .\nsecond_end:\n"
    /* No permission check linked in: everything is refused. */
    ".balign 4\nunowned_begin:\n"
    STEP(30) "adr x0, u_f\nmov x1, #5\nmov x2, #0\n" CALL(30) REFUSED
    STEP(31) STAT(u_f, 5) HIDDEN STAT(u_root, 1) HIDDEN
    "mov x0, #0\n" CALL(0) "b .\nu_f: .ascii \"/RO/F\"\nu_root: .ascii \"/\"\nunowned_end:\n.popsection\n");

static int seed(int slot, const char *path)
{
    g_svc_ram_files[slot].ram = (uint8_t *)malloc(SVC_RAM_FILE_MAX);
    if (!g_svc_ram_files[slot].ram) return 0;
    __builtin_memcpy(g_svc_ram_files[slot].ram, "SEED", 4);
    __builtin_strcpy(g_svc_ram_files[slot].path, path);
    g_svc_ram_files[slot].size = 4;
    g_svc_ram_files[slot].used = 1;
    return 1;
}

static uint64_t run(const unsigned char *begin, const unsigned char *end)
{
    uint64_t root = rt_arm64_user_as_create(), code = root + ARM64_UAS_TABLE_BYTES;
    uint64_t size = (uint64_t)(end - begin);
    if (!root || size > 4096) return 90;
    arm64_zero_page(code);
    arm64_zero_page(code + 4096);
    __builtin_memcpy((void *)(uintptr_t)code, begin, size);
    arm64_sync_icache_range(code, size);
    if (!rt_arm64_user_as_map_page(root, 0x1000, code, ARM64_VM_USER) ||
        !rt_arm64_user_as_map_page(root, 0x10000, code + 4096,
            ARM64_VM_USER | ARM64_VM_WRITABLE | ARM64_VM_NO_EXECUTE)) return 91;
    rt_arm64_record_user_handoff(0x1000, 0x10ff0, root);
    if (rt_arm64_probe_recorded_user_handoff() != 1) return 92;
    return arm64_enter_user_virtual(root, 0x1000, 0x10ff0, ARM64_MAIR_VALUE, ARM64_TCR_VALUE);
}

static uint64_t check(void)
{
    if (!seed(0, "/NO/S") || !seed(1, "/RO/F")) return 80;
#ifdef NO_OWNER
    return run(unowned_begin, unowned_end);
#endif
    uint64_t failure = run(first_begin, first_end);
    if (failure) return failure;
    int secret = svc_ram_find("/NO/S");
    if (secret != 0 || g_svc_ram_files[0].size != 4 ||
        __builtin_memcmp(g_svc_ram_files[0].ram, "SEED", 4)) return 81;
    if (svc_ram_find("/NO/N") >= 0 || svc_ram_find("/RO/F") != 1 ||
        svc_ram_find("/OK/A") >= 0 || svc_ram_find("/OK/B") < 0) return 82;
    for (int fd = 3; fd < SVC_MAX_FDS; fd++)
        if (g_svc_fds[fd].used) return 83; /* exit must close them */
    if (!left_open.used) return 84;
    g_svc_fds[9] = left_open;
    return run(second_begin, second_end);
}

void spl_start(void)
{
    uint64_t sctlr_cur;
    __asm__ volatile("mrs %0, sctlr_el1" : "=r"(sctlr_cur));
    if (!(sctlr_cur & 1ULL)) {
        __asm__ volatile("msr mair_el1, %0\nmsr tcr_el1, %1\ndsb sy\nisb"
            : : "r"(ARM64_MAIR_VALUE), "r"(ARM64_TCR_VALUE) : "memory");
    }
    uint64_t failure = check();
    if (failure) {
        serial_puts("EL0_FILE_PERMISSION_FAILURE_STEP=");
        serial_put_dec(failure);
        serial_puts("\n");
    } else {
        serial_puts("EL0_FILE_PERMISSION_OK\n");
    }
    register uint64_t psci __asm__("x0") = 0x84000008U;
    __asm__ volatile("hvc #0" : "+r"(psci) : : "memory");
}
