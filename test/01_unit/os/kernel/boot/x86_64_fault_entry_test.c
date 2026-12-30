/* simpleos_fault of the x86_64 boot runtime: who ends, and that nothing goes on. */
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static char serial[4096];
static jmp_buf stopped;
static int64_t exited;
static int fails;
#define CHECK(c) do { if (!(c)) { fails++; printf("FAIL line %d: %s\n%s\n", __LINE__, #c, serial); } } while (0)
static void _serial_puts_impl(const char *s) { strncat(serial, s, sizeof serial - strlen(serial) - 1); }
static void serial_put_hex(uint64_t v) { char b[24]; snprintf(b, sizeof b, "0x%llx", (unsigned long long)v); _serial_puts_impl(b); }
static void serial_put_dec(int64_t v) { char b[24]; snprintf(b, sizeof b, "%lld", (long long)v); _serial_puts_impl(b); }
static void rt_x86_ring3_exit(int64_t status) { exited = status; longjmp(stopped, 2); }
#define STOP() longjmp(stopped, 1)
#include "fault.inc"

/* 1: the processor stops, 2: the program ends. */
static int fault(uint64_t vector, uint64_t cs, uint64_t rbp) {
    uint64_t frame[7] = {vector, 0, 0x401000, cs, 2, 0, 0};
    serial[0] = 0; exited = -1;
    int how = setjmp(stopped);
    if (!how) simpleos_fault(frame, rbp);
    return how;
}

int main(int argc, char **argv) {
    uint64_t outer[2] = {0, 0x2222}, inner[2] = {(uint64_t)(uintptr_t)outer, 0x1111};
    /* Vector 18 (machine check) is always a kernel fault, even from ring 3 CS. */
    if (argc > 1 && strcmp(argv[1], "mcheck") == 0) {
        CHECK(fault(18, 0x2b, (uint64_t)(uintptr_t)inner) == 1 && exited == -1);
        CHECK(strstr(serial, "[PANIC] kernel fault vector=18 rip=0x401000") && strstr(serial, "0x1111"));
        CHECK(fault(18, 0x2b, 0) == 1 && serial[0] == 0);
        return fails != 0;
    }
    static const uint64_t vectors[] = {0, 6, 13, 14};
    for (int i = 0; i < 4; i++) {
        CHECK(fault(vectors[i], 0x2b, 0) == 2 && exited == 139);
        CHECK(strstr(serial, "user program vector=") && strstr(serial, "status=139") && !strstr(serial, "PANIC"));
    }
    /* A fault of the kernel prints its callers and stops, a second one only stops. */
    CHECK(fault(14, 0x08, (uint64_t)(uintptr_t)inner) == 1 && exited == -1);
    CHECK(strstr(serial, "[PANIC] kernel fault vector=14 rip=0x401000") && strstr(serial, "0x1111"));
    CHECK(fault(14, 0x08, 0) == 1 && serial[0] == 0);
    return fails != 0;
}
