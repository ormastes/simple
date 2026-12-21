/*
 * Host selfcheck: x86_64 freestanding rt_unwrap_or_trap must unwrap the
 * POSITIONAL Result/Option enums the seed emits (Ok=0/Err=1, Some=0/None=1),
 * not only the legacy name-hashed discriminants.
 *
 * Bug simpleos_x86_64_desktop_degraded_no_disk_2026-12-21: the seed lowers
 * `Ok(DmaAddrs(...))` to rt_enum_new(0, 0, payload). The freestanding
 * rt_unwrap_or_trap matched only the hashed Ok tag, so `.unwrap()` returned
 * the 24-byte enum WRAPPER. The caller then read DmaAddrs.phys from wrapper
 * offset 8 (enum_id|discriminant = 0) -> sq_phys=0 -> nvme-queue-sq-missing;
 * the same path gave pcimgr's DeviceGrant bar0_phys=0. `.is_err()` stayed
 * correct (rt_enum_check_variant is positional), which is why the tag looked
 * right and the fields did not.
 *
 * Compiles the SAME header the x86_64 SimpleOS kernel links.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int expect_panic;
static void fv_selfcheck_panic(const char *message)
{
    if (expect_panic) {
        printf("expected panic: %s\n", message);
        exit(0);
    }
    fprintf(stderr, "unexpected freestanding panic: %s\n", message);
    exit(3);
}

#define SIMPLEOS_FV_ALLOC(size) malloc(size)
#define SIMPLEOS_FV_PANIC(message) fv_selfcheck_panic(message)
#include "../../../examples/09_embedded/simple_os/arch/common/boot/freestanding_value_registry_impl.h"

static int checks;
#define CHECK(cond)                                                        \
    do {                                                                   \
        checks += 1;                                                       \
        if (!(cond)) {                                                     \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
            exit(1);                                                       \
        }                                                                  \
    } while (0)

/* Same 24-byte layout as baremetal_stubs.c rt_enum_new. */
static RuntimeValue mk_enum(uint32_t enum_id, uint32_t disc, RuntimeValue payload)
{
    SimpleOsFreestandingEnumV1 *e = malloc(sizeof(*e));
    memset(e, 0, sizeof(*e));
    e->hdr.type = HEAP_ENUM;
    e->enum_id = enum_id;
    e->discriminant = disc;
    e->payload = payload;
    return (RuntimeValue)((uintptr_t)e | 1u);
}

int main(int argc, char **argv)
{
    /* A struct payload like DmaAddrs(virt, phys, handle). */
    int64_t *dma = malloc(24);
    dma[0] = 0x200000; dma[1] = 0x7000; dma[2] = 5;
    RuntimeValue payload = (RuntimeValue)((uintptr_t)dma | 1u);

    if (argc > 1 && strcmp(argv[1], "err") == 0) {
        expect_panic = 1;
        rt_unwrap_or_trap(mk_enum(0, 1, payload));
        fprintf(stderr, "FAIL: unwrap on positional Err did not trap\n");
        return 1;
    }

    CHECK(rt_unwrap_or_trap(mk_enum(0, 0, payload)) == payload);  /* seed Ok */
    CHECK(rt_unwrap_or_trap(mk_enum(2, 0, payload)) == payload);  /* Result id 2 */
    CHECK(rt_unwrap_or_trap(mk_enum(1, 0, payload)) == payload);  /* Some */
    CHECK(rt_unwrap_or_trap(mk_enum(0, 2405352012u, payload)) == payload); /* legacy Ok */
    CHECK(rt_unwrap_or_trap(mk_enum(1, 4053299545u, payload)) == payload); /* legacy Some */
    /* The field the NVMe admin queue read: phys must survive the unwrap. */
    int64_t *got = (int64_t *)((uintptr_t)rt_unwrap_or_trap(mk_enum(0, 0, payload)) & ~(uintptr_t)7);
    CHECK(got[1] == 0x7000);
    printf("PASS freestanding_unwrap_positional_result %d checks\n", checks);
    return 0;
}
