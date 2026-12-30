/* Host and bare-metal harness for slot_cases.spl. No libc on the 32-bit
 * targets; output and exit go through semihosting, on x86_32 through the
 * serial port and the ACPI power-off port. SLOT_TAG=1 makes rt_alloc
 * return ptr|1, as the ARM32 and x86_32 SimpleOS runtimes do. */
#include <stddef.h>
#include <stdint.h>

#ifndef SLOT_TAG
#define SLOT_TAG 0
#endif

#if defined(__arm__) || defined(__i386__) || (defined(__riscv) && __riscv_xlen == 32)
#define BARE32 1
#endif

extern void slot_cases_run(void);
__attribute__((weak)) void slot_setup(void) {}
static int64_t checks, failures, last_alloc;
static uint8_t heap[1 << 16] __attribute__((aligned(16)));
static size_t heap_used;

static void put(const char *s);
static void finish(int ok);

#if defined(BARE32)
#if defined(__i386__)
static void put(const char *s) { while (*s) __asm__ volatile("outb %0, %1" : : "a"(*s++), "Nd"((uint16_t)0x3f8)); }
static void finish(int ok)
{
    (void)ok; /* power-off has no status: run.shs reads the summary line */
    __asm__ volatile("outw %0, %1" : : "a"((uint16_t)0x2000), "Nd"((uint16_t)0x604));
    for (;;) { }
}
#else
static uintptr_t semihost(uintptr_t op, uintptr_t arg)
{
#if defined(__arm__)
    register uintptr_t r0 __asm__("r0") = op;
    register uintptr_t r1 __asm__("r1") = arg;
    __asm__ volatile("svc #0x123456" : "+r"(r0) : "r"(r1) : "memory", "lr");
    return r0;
#else
    register uintptr_t a0 __asm__("a0") = op;
    register uintptr_t a1 __asm__("a1") = arg;
    __asm__ volatile(".option push\n.option norvc\n.balign 16\n"
                     "slli zero, zero, 0x1f\nebreak\nsrai zero, zero, 7\n.option pop"
                     : "+r"(a0) : "r"(a1) : "memory");
    return a0;
#endif
}
static void put(const char *s) { semihost(0x04, (uintptr_t)s); }
static void finish(int ok)
{
    semihost(0x18, ok ? 0x20026 : 0x20023); /* ApplicationExit / RunTimeError */
    for (;;) { }
}
#endif
void *memset(void *d, int c, size_t n) { uint8_t *p = d; while (n--) *p++ = (uint8_t)c; return d; }
void *memcpy(void *d, const void *s, size_t n) { uint8_t *p = d; const uint8_t *q = s; while (n--) *p++ = *q++; return d; }
static uint8_t stack[1 << 16] __attribute__((aligned(16), used));
void harness_main(void);
#if defined(__arm__)
__attribute__((naked, section(".text.start"))) void _start(void)
{
    __asm__ volatile("ldr sp, =stack + 65536\n bl harness_main\n");
}
#elif defined(__i386__)
/* Multiboot header, then a stack, the x87 and SSE. */
__asm__(".section .text.start,\"ax\"\n.balign 4\n.long 0x1BADB002, 0, -0x1BADB002\n.previous");
__attribute__((naked, section(".text.start"))) void _start(void)
{
    __asm__ volatile("movl $stack + 65536, %esp\n movl %cr0, %eax\n andl $~4, %eax\n orl $2, %eax\n movl %eax, %cr0\n"
                     "movl %cr4, %eax\n orl $0x600, %eax\n movl %eax, %cr4\n fninit\n call harness_main\n");
}
/* Any fault would otherwise hang until the timeout; it still fails the run. */
#else
__attribute__((naked, section(".text.start"))) void _start(void)
{
    __asm__ volatile("la sp, stack + 65536\n call harness_main\n");
}
#endif
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static void put(const char *s) { fputs(s, stdout); }
static void finish(int ok) { fflush(stdout); exit(ok ? 0 : 1); }
#endif

static void put_hex(uint64_t v)
{
    char b[17];
    for (int i = 0; i < 16; i++) b[i] = "0123456789abcdef"[(v >> (60 - 4 * i)) & 15];
    b[16] = 0;
    put(b);
}

/* The compiler emits `call ptr @rt_alloc(i64)`. */
void *rt_alloc(int64_t size)
{
    last_alloc = size;
    size_t n = ((size_t)size + 15u) & ~(size_t)15u;
    if (size <= 0 || heap_used + n > sizeof heap) { put("SLOT heap exhausted\n"); finish(0); }
    uint8_t *p = heap + heap_used;
    heap_used += n;
    memset(p, 0xA5, n);
    return (void *)((uintptr_t)p | SLOT_TAG);
}
void *rt_alloc_ptrmap(int64_t size, int64_t map) { (void)map; return rt_alloc(size); }
/* Release token 0 = never release (src/runtime/runtime.h). */
int64_t rt_object_unscoped(int64_t v) { (void)v; return 0; }
int64_t rt_object_release_ok(int64_t token) { (void)token; return 0; }
void rt_free(void *p) { (void)p; }
_Bool rt_is_none(int64_t v) { return v == 0 || v == 3; }

int64_t slot_in(int64_t v) { __asm__ volatile("" : : : "memory"); return v; }
int64_t slot_last_alloc(void) { return last_alloc; }
double slot_f64(int64_t bits) { union { int64_t i; double d; } u = { .i = bits }; return u.d; }
int64_t slot_f64_bits(double v) { union { double d; int64_t i; } u = { .d = v }; return u.i; }
void slot_check(int64_t id, int64_t got, int64_t want)
{
    checks++;
    if (got == want) return;
    failures++;
    put("SLOT FAIL id="); put_hex((uint64_t)id);
    put(" got="); put_hex((uint64_t)got);
    put(" want="); put_hex((uint64_t)want); put("\n");
}

#if defined(BARE32)
void harness_main(void)
#else
int main(void)
#endif
{
#if defined(__i386__)
    put("\n"); /* SeaBIOS leaves the cursor in a line */
#endif
    slot_setup();
    slot_cases_run();
    put("SLOT checks="); put_hex((uint64_t)checks);
    put(" failures="); put_hex((uint64_t)failures); put("\n");
    finish(checks > 0 && failures == 0);
}
