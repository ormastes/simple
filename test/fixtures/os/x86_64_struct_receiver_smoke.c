/* Freestanding x86_64 smoke verifying rt_struct_alloc + rt_struct_receiver_valid
 * directly against arch/x86_64/boot/freestanding_value_registry.c. */
#include <stdint.h>
#include <stddef.h>
#include "examples/09_embedded/simple_os/arch/common/boot/freestanding_value_registry.h"

struct ServiceWatch {
    int64_t pid;
    int64_t restarts;
};

int simpleos_struct_receiver_smoke(void) {
    struct ServiceWatch *w = (struct ServiceWatch *)rt_struct_alloc((int64_t)sizeof(struct ServiceWatch));
    if (!w) return 1;
    w->pid = 40;
    w->restarts = 2;
    if (!rt_struct_receiver_valid((RuntimeValue)(uintptr_t)w, 0, 8)) return 2;
    if (!rt_struct_receiver_valid((RuntimeValue)(uintptr_t)w, 8, 8)) return 3;
    if (rt_struct_receiver_valid((RuntimeValue)(uintptr_t)w, 16, 1)) return 4;
    return (w->pid + w->restarts == 42) ? 0 : 5;
}
