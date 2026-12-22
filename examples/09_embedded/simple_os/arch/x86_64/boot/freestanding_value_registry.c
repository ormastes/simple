#include <stddef.h>
#include <stdint.h>
#include "../../common/baremetal_runtime.h"

extern void *malloc(size_t size);
extern void serial_puts(const char *message);

__attribute__((noreturn)) static void simpleos_x86_fv_panic(const char *message)
{
    serial_puts("[PANIC] freestanding value registry: ");
    serial_puts(message);
    serial_puts("\r\n");
    for (;;) __asm__ volatile("cli; hlt");
}

/* The struct registry keeps the address of every struct for good, so the heap
 * collector could free none of them. It refuses to run once this is set. */
int simpleos_fv_structs_registered;
#define SIMPLEOS_FV_STRUCT_REGISTERED() (simpleos_fv_structs_registered = 1)
#define SIMPLEOS_FV_ALLOC(size) malloc(size)
#define SIMPLEOS_FV_PANIC(message) simpleos_x86_fv_panic(message)
#include "../../common/boot/freestanding_value_registry_impl.h"
