/* A program run through the x86_64 bare-exec handlers may touch only the files
 * its permissions allow, and only pass addresses that are its own. Runs real
 * ring-3 programs through the real SYSCALL entry, with a FAT32 disk on NVMe.
 *
 * Built twice: with -DUSER_PROGRAM as the flat user image, then as the kernel
 * that embeds it. */
#define USER_BASE  0x8000000000ull           /* PML4[1]: nothing of the kernel */
#define USER_DATA  (USER_BASE + 0x10000)     /* writable */
#define USER_RO    (USER_BASE + 0x11000)     /* read-only */
#define USER_LAST  (USER_BASE + 0x12000)     /* writable, then a kernel page */
#define USER_KPAGE (USER_BASE + 0x13000)     /* present, not user */
#define USER_NONE  (USER_BASE + 0x20000)     /* not mapped */
#define USER_HUGE  (USER_BASE + 0x200000)    /* writable 2 MiB page */
#define USER_UNDER (USER_BASE + 0x400000)    /* user page below a kernel-only level */
#define USER_HEAP  (USER_BASE + 0x100000)    /* two pages, then a kernel page */
struct args { unsigned long which, kernel, spoof; };

#ifdef USER_PROGRAM
typedef unsigned long u64;
static long sys(u64 n, u64 a, u64 b, u64 c, u64 d, u64 e, u64 f)
{
    long r;
    register u64 r10 __asm__("r10") = d, r8 __asm__("r8") = e, r9 __asm__("r9") = f;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
        : "rcx", "r11", "memory");
    return r;
}
#define P(s) (u64)(s), sizeof(s) - 1
#define OPEN(s, flags) sys(30, P(s), flags, 0, 0, 0)
#define STAT(s) sys(34, P(s), USER_DATA + 0x100, 0, 0, 0)
#define READ(fd, p, n) sys(31, fd, p, n, 0, 0, 0)
#define WRITE(fd, p, n) sys(32, fd, p, n, 0, 0, 0)
#define UNLINK(s) sys(39, P(s), 0, 0, 0, 0)
#define RENAME(a, b) sys(44, P(a), P(b), 0, 0)
#define SEEK(fd, off) sys(46, fd, off, 0, 0, 0, 0)
/* The exit status is the line that failed. */
#define IS(expr, want) do { if ((expr) != (want)) sys(0, __LINE__, 0, 0, 0, 0, 0); } while (0)
#define SIZE (*(volatile u64 *)(USER_DATA + 0x100 + 48))
#define BYTE(p) (*(volatile unsigned char *)(p))

static void first(volatile struct args *arg)
{
    const u64 buf = USER_DATA + 0x200, k = arg->kernel;
    /* Granted, refused, relative, and by the file the check names. */
    long fd = OPEN("/OK/A.TXT", 0);
    IS(fd, 3); IS(READ(fd, buf, 8), 4); IS(BYTE(buf), 'A');
    IS(OPEN("/NO/S.TXT", 0), -1); IS(OPEN("/NO/S.TXT", 1), -1); IS(OPEN("/NO/N.TXT", 0x41), -1);
    IS(OPEN("/RO/F.TXT", 0), 4); IS(OPEN("/RO/F.TXT", 2), -1); IS(OPEN("/RO/F.TXT", 0x41), -1);
    IS(OPEN("AS/OK", 0), 5); IS(READ(5, buf, 8), 4); IS(BYTE(buf), 'A');
    /* A refused file and a missing one look the same to stat. */
    IS(STAT("/NO/S.TXT"), -2); IS(STAT("/NO/N.TXT"), -2); IS(STAT("/OK/N.TXT"), -2);
    IS(STAT("AS/OK"), 0); IS(SIZE, 4); IS(STAT("/"), 0);
    /* "/dir/name" may be found as "/name" only if "/name" is granted too. */
    IS(OPEN("/OK/SECRET.TXT", 0), -2); IS(STAT("/OK/SECRET.TXT"), -2);
    IS(STAT("/OK/FLAT.TXT"), 0); IS(SIZE, 5);
    IS(OPEN("/OK/FLAT.TXT", 0), 6); IS(READ(6, buf, 8), 5); IS(BYTE(buf), 'F');
    /* A name that does not fit is refused, never cut. */
    static const char longname[] = "/OK/0123456789012345678901234567890123456789012345678901234567890"
        "1234567890123456789012345678901234567890";
    IS(OPEN(longname, 0x41), -36); IS(STAT(longname), -36);
    IS(sys(30, (u64)longname, 300, 0, 0, 0, 0), -36); IS(sys(30, (u64)"/OK/A.TXT\0x", 11, 0, 0, 0, 0), -22);
    /* Writes, renames and deletes. */
    IS(OPEN("/OK/OUT", 0x41), 7); IS(WRITE(7, USER_RO, 4), 4);
    IS(RENAME("/OK/OUT", "/NO/OUT"), -1); IS(RENAME("/NO/S.TXT", "/OK/OUT"), -1);
    IS(RENAME("/OK/OUT", "/OK/NEW"), 0); IS(UNLINK("/NO/S.TXT"), -1); IS(UNLINK("/OK/NEW"), 0);
    /* Only the two exact names are the random device, and only for reading. */
    IS(OPEN("/dev/urandom", 0), 8); IS(READ(8, buf, 8), 8);
    IS(OPEN("/dev/random", 0x41), -1); IS(OPEN("/dev/urandom", 1), -1); IS(OPEN("/dev/urandomX", 0), -1);
    IS(OPEN("/NO/urandom", 0), -1); IS(OPEN("/OK/notrandom", 0), -2);
    /* Addresses that are not the program's: a kernel address, a kernel page in
     * its own range, no page, a read-only page for a write, a range that runs
     * into a kernel page, a range that wraps, and a kernel-only upper level. */
    const u64 bad[] = { k, USER_KPAGE, USER_NONE, USER_LAST + 0xff8, ~0ull - 7, USER_UNDER, arg->spoof };
    for (int i = 0; i < 7; i++) {
        IS(READ(8, bad[i], 16), -14); IS(SEEK(3, 0), 0);
        IS(WRITE(7, bad[i], 16), -14); IS(WRITE(1, bad[i], 16), -14);
        IS(sys(30, bad[i], 16, 0, 0, 0, 0), -14); IS(sys(39, bad[i], 16, 0, 0, 0, 0), -14);
        IS(sys(44, bad[i], 16, P("/OK/X"), 0, 0), -14); IS(sys(44, P("/OK/X"), bad[i], 16, 0, 0), -14);
        IS(sys(34, bad[i], 16, buf, 0, 0, 0), -14); IS(sys(34, P("/"), bad[i], 0, 0, 0), -14);
        IS(sys(34, 3, 0, bad[i], 1, 0, 0), -14);
        IS(sys(50, 0, bad[i], 0, 0, 0, 0), -14);
        if (i != 3) { IS(READ(3, bad[i], 4), -14); IS(sys(47, bad[i], 16, 0, 0, 0, 0), -14); }
    }
    IS(READ(8, USER_RO, 8), -14); IS(sys(47, USER_RO, 16, 0, 0, 0, 0), -14);
    IS(sys(50, 0, USER_RO, 0, 0, 0, 0), -14); IS(sys(34, P("/"), USER_RO, 0, 0, 0), -14);
    IS(WRITE(7, USER_RO, 1ull << 40), -14);
    IS(READ(8, USER_HUGE + 0x1000, 0x2000), 0x2000); IS(READ(8, USER_LAST + 0xff8, 8), 8);
    /* An offset far past the end must not wrap around the output limit. */
    IS(SEEK(7, ~0ull - 1), -2); IS(WRITE(7, buf, 4), -28); IS(SEEK(7, 4), 4);
    /* Mapping a file writes only where the program could. */
    IS(sys(10, 0, ~0ull, 3, 2, 3, 0), -12); IS(sys(10, 0, 4, 3, 2, 3, 0), (long)USER_HEAP);
    IS(BYTE(USER_HEAP), 'A'); IS(sys(10, 0, 0x2000, 3, 2, 3, 0), -14);
    sys(0, 0, 0, 0, 0, 0, 0); /* with everything still open */
}

static void second(void)
{
    const u64 buf = USER_DATA + 0x200;
    for (u64 fd = 3; fd < 11; fd++) { IS(READ(fd, buf, 4), 0); IS(WRITE(fd, buf, 4), -9); }
    IS(STAT("/OK/NEW"), -2);
    IS(OPEN("/OK/OUT2", 0x41), 3); IS(OPEN("/RO/F.TXT", 0), 4);
    /* The first program wrote "READ" at the start of the same buffer. */
    IS(SEEK(3, 8), 8); IS(WRITE(3, buf, 1), 1); IS(SEEK(3, 0), 0);
    IS(READ(3, buf, 9), 9); IS(BYTE(buf), 0);
    sys(0, 0, 0, 0, 0, 0, 0);
}

/* No permission check is linked: every path is refused. */
static void unowned(void)
{
    IS(OPEN("/OK/A.TXT", 0), -1); IS(OPEN("/OK/OUT", 0x41), -1); IS(STAT("/"), -2);
    IS(STAT("/OK/A.TXT"), -2); IS(UNLINK("/OK/A.TXT"), -1); IS(RENAME("/OK/A.TXT", "/OK/B"), -1);
    IS(OPEN("/dev/urandom", 0), 3);
    sys(0, 0, 0, 0, 0, 0, 0);
}

__attribute__((section(".text.start"), noreturn)) void start(void)
{
    volatile struct args *arg = (volatile struct args *)USER_DATA;
    if (arg->which == 1) first(arg);
    if (arg->which == 2) second();
    if (arg->which == 3) unowned();
    for (;;) sys(0, 1, 0, 0, 0, 0, 0);
}
#else
#include "../../../examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c"

extern int64_t rt_x86_enter_user_first(uint64_t rip, uint64_t rsp, uint64_t cs,
    uint64_t ss, uint64_t rflags, uint64_t cr3);
extern const unsigned char user_begin[], user_end[];
__asm__(".pushsection .rodata.user,\"a\"\nuser_begin: .incbin \"" USER_IMAGE "\"\nuser_end:\n.popsection\n");

#ifndef NO_OWNER
/* Stands in for the Simple permission record: /OK is writable, /RO readable,
 * and of the root files only FLAT.TXT. "AS/OK" is a relative name. */
int64_t spl_shim_file_kernel_path_authorize(uint64_t operation, uint64_t src, uint64_t len,
    uint64_t flags, uint64_t out, uint64_t cap)
{
    const char *path = (const char *)(uintptr_t)src;
    char *dst = (char *)(uintptr_t)out;
    if (!strncmp(path, "AS/OK", 6)) { path = "/OK/A.TXT"; len = 9; }
    int ok = !strncmp(path, "/OK/", 4) || (operation == 34 && !strcmp(path, "/")) ||
        ((!strncmp(path, "/RO/", 4) || !strcmp(path, "/FLAT.TXT")) &&
         (operation == 34 || (operation == 30 && !(flags & 0x243))));
    if (!ok) { memcpy(dst, "/OK/A.TXT", 9); return operation == 34 ? -2 : -1; }
    if (len > cap) return -36;
    memcpy(dst, path, len);
    return (int64_t)len;
}
#endif

#define PAGE __attribute__((aligned(4096)))
typedef uint64_t table[512];
static PAGE table pml4, pdpt, pd, pt, under_pt, low_pdpt, low_pd, low_pt, fake;
static PAGE uint8_t code[0x8000], data[4][4096], heap[2][4096];
#define HUGE 0x20000000ull                       /* unused RAM */
#define PA(p) ((uint64_t)(uintptr_t)(p))

static uint64_t kernel_cr3(void)
{
    uint64_t v;
    __asm__ __volatile__("mov %%cr3,%0" : "=r"(v));
    return v & 0x000ffffffffff000ull;
}

static int64_t run(uint64_t which)
{
    const uint64_t root = kernel_cr3();
    memset(data, 0, sizeof data);
    memcpy(code, user_begin, (uint64_t)(user_end - user_begin));
    memcpy(pml4, (void *)(uintptr_t)root, 4096);
    pml4[1] = PA(pdpt) | 7;
    pdpt[0] = PA(pd) | 7;
    pd[0] = PA(pt) | 7;
    pd[1] = HUGE | 0x87;
    pd[2] = PA(under_pt) | 3;                       /* the level is kernel-only */
    under_pt[0] = PA(data[3]) | 7;
    for (int i = 0; i < 8; i++) pt[i] = PA(code + i * 4096) | 5;
    for (int i = 0; i < 4; i++) pt[0x10 + i] = PA(data[i]) | (i == 1 ? 5 : i == 3 ? 3 : 7);
    pt[0x100] = PA(heap[0]) | 7; pt[0x101] = PA(heap[1]) | 7;
    pt[0x102] = PA(data[3]) | 3;

    /* The program covers the address of its own top page table with a page it
     * filled itself: one that calls a kernel page (`spoof`) its own. */
    const uint64_t *old_pdpt = (uint64_t *)(uintptr_t)(pml4[0] & 0x000ffffffffff000ull);
    const uint64_t pa = PA(pml4);
    memcpy(low_pdpt, old_pdpt, 4096);
    const uint64_t *old_pd = (uint64_t *)(uintptr_t)(old_pdpt[pa >> 30] & 0x000ffffffffff000ull);
    memcpy(low_pd, old_pd, 4096);
    for (uint64_t i = 0; i < 512; i++) low_pt[i] = ((pa & ~0x1fffffull) + i * 4096) | 3;
    memcpy(fake, pml4, 4096);
    fake[2] = PA(pdpt) | 7;                          /* spoof: user, says the fake */
    pml4[2] = PA(pdpt) | 3;                          /* kernel-only, says the CPU */
    low_pt[(pa >> 12) & 511] = PA(fake) | 7;
    low_pd[(pa >> 21) & 511] = PA(low_pt) | 7;
    low_pdpt[pa >> 30] = PA(low_pd) | 7;
    pml4[0] = PA(low_pdpt) | 7;

    volatile struct args *arg = (volatile struct args *)data[0];
    arg->which = which;
    arg->kernel = HUGE + 0x400;                  /* mapped, not user */
    arg->spoof = (2ull << 39) + 0x10000;
    memcpy(data[1], "READONLY", 8);
    _user_heap_base = _user_heap_cur = USER_HEAP;
    _user_heap_end = USER_HEAP + 0x3000;
    if (rt_x86_exec_token_install(which, 1, PA(pml4)) != 1) return 9001;
    if (!_bare_exec_mode) return 9002;
    rt_x86_enter_user_first(USER_BASE, USER_LAST + 0xff0, 0x2B, 0x23, 0x3002, PA(pml4));
    if (_bare_exec_mode) return 9003;                /* later calls are not this program's */
    if (kernel_cr3() != root) return 9004;
    int64_t rc = -1;
    if (rt_x86_exec_token_take_result_v2(which, 1, PA(pml4), &rc) != 1) return 9005;
    for (int i = 0; i < 4096; i++) if (data[3][i]) return 9006;   /* the kernel page */
    return rc;
}

static int64_t check(void)
{
    if (simpleos_nvme_init() != 0) return 9100;
#ifdef NO_OWNER
    return run(3);
#else
    int64_t rc = run(1);
    if (rc) return rc;
    if ((rc = run(2)) != 0) return rc;
    /* A cancelled launch leaves the mode off too. */
    if (rt_x86_exec_token_install(5, 1, 0x1000) != 1 ||
        rt_x86_exec_token_cancel(5, 1, 0x1000) != 1 || _bare_exec_mode) return 9007;
    return 0;
#endif
}

void spl_start(void)
{
    rt_x86_install_syscall_entry_raw();
    rt_x86_tss_init();
    int64_t rc = check();
    serial_puts(rc ? "BARE_EXEC_FILE_PERMISSION_FAIL line=" : "BARE_EXEC_FILE_PERMISSION_OK rc=");
    serial_put_dec(rc);
    serial_puts("\r\n");
    __asm__ __volatile__("outw %0,%1" : : "a"((uint16_t)0x2000), "Nd"((uint16_t)0x604)); /* ACPI off */
    for (;;) __asm__ __volatile__("cli; hlt");
}
#endif
