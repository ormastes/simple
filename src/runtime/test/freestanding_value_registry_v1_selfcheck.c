/*
 * Host selfcheck for the SimpleOS freestanding value registry (ABI v1).
 *
 * Compiles the SAME implementation header the x86_64 SimpleOS target links
 * (arch/common/boot/freestanding_value_registry_impl.h) with host allocator
 * and panic hooks, then performs the struct-receiver field read that
 * doc/08_tracking/bug/simpleos_target_struct_receiver_valid_missing_2026-08-11.md
 * asks for: allocate a struct, ask rt_struct_receiver_valid for each field
 * access the way compiled code does, and only then load the field.
 *
 * Driven by scripts/check/check-freestanding-value-registry-v1.shs.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void fv_selfcheck_panic(const char *message)
{
    fprintf(stderr, "unexpected freestanding value registry panic: %s\n", message);
    exit(3);
}

#define SIMPLEOS_FV_ALLOC(size) malloc(size)
#define SIMPLEOS_FV_PANIC(message) fv_selfcheck_panic(message)
#include "../../../examples/09_embedded/simple_os/arch/common/boot/freestanding_value_registry_impl.h"

/* The kernel runtime owns these two; here they cover the wide values only. */
RuntimeValue rt_value_int(RuntimeValue value) { return simpleos_word_value((uint64_t)value); }
RuntimeValue rt_value_as_int(RuntimeValue value) { return rt_value_unbox_int(value); }

static int checks;

#define CHECK(cond)                                                        \
    do {                                                                   \
        checks += 1;                                                       \
        if (!(cond)) {                                                     \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
            exit(1);                                                       \
        }                                                                  \
    } while (0)

/* Guarded field load: the shape native codegen emits for `receiver.field`. */
static int guarded_load_i64(void *receiver, int64_t offset, int64_t *out)
{
    if (!rt_struct_receiver_valid((RuntimeValue)(uintptr_t)receiver, offset, 8)) return 0;
    memcpy(out, (const char *)receiver + offset, 8);
    return 1;
}

int main(void)
{
    /* struct ServiceWatch-like receiver: three 8-byte fields. */
    int64_t *watch = (int64_t *)rt_struct_alloc(24);
    CHECK(watch != NULL);
    watch[0] = 11;
    watch[1] = -22;
    watch[2] = 0x1122334455667788;

    int64_t field = 0;
    CHECK(guarded_load_i64(watch, 0, &field) && field == 11);
    CHECK(guarded_load_i64(watch, 8, &field) && field == -22);
    CHECK(guarded_load_i64(watch, 16, &field) && field == 0x1122334455667788);

    /* Narrow accesses inside the last field are valid, anything past it is not. */
    CHECK(rt_struct_receiver_valid((RuntimeValue)(uintptr_t)watch, 23, 1) == 1);
    CHECK(rt_struct_receiver_valid((RuntimeValue)(uintptr_t)watch, 24, 1) == 0);
    CHECK(rt_struct_receiver_valid((RuntimeValue)(uintptr_t)watch, 20, 8) == 0);
    CHECK(guarded_load_i64(watch, 24, &field) == 0);

    /* A heap-tagged receiver names the same allocation. */
    CHECK(rt_struct_receiver_valid(ENCODE_PTR(watch), 8, 8) == 1);

    /* Rejected receivers: nil, bad offset/width, memory rt_struct_alloc never returned. */
    int64_t stack_struct[3] = { 1, 2, 3 };
    CHECK(rt_struct_receiver_valid(0, 0, 8) == 0);
    CHECK(rt_struct_receiver_valid((RuntimeValue)(uintptr_t)watch, -8, 8) == 0);
    CHECK(rt_struct_receiver_valid((RuntimeValue)(uintptr_t)watch, 0, 0) == 0);
    CHECK(rt_struct_receiver_valid((RuntimeValue)(uintptr_t)stack_struct, 0, 8) == 0);
    CHECK(guarded_load_i64(stack_struct, 0, &field) == 0);
    CHECK(rt_struct_alloc(0) == NULL);
    CHECK(rt_struct_alloc(-8) == NULL);

    /* A second allocation is tracked independently of the first. */
    int64_t *other = (int64_t *)rt_struct_alloc(8);
    CHECK(other != NULL);
    other[0] = 77;
    CHECK(guarded_load_i64(other, 0, &field) && field == 77);
    CHECK(rt_struct_receiver_valid((RuntimeValue)(uintptr_t)other, 8, 8) == 0);
    CHECK(guarded_load_i64(watch, 8, &field) && field == -22);

    /* Wide values are identified by their own header and round-trip all 64 bits. */
    RuntimeValue wide = rt_value_u64((RuntimeValue)0xFFFFFFFFFFFFFFFFull);
    CHECK((uint64_t)rt_value_as_u64(wide) == 0xFFFFFFFFFFFFFFFFull);
    CHECK((uint64_t)rt_value_unbox_int(wide) == 0xFFFFFFFFFFFFFFFFull);
    CHECK(rt_value_unbox_int(ENCODE_INT(5)) == 5);
    CHECK(rt_value_as_u64(ENCODE_INT(5)) == 5);

    /* unwrap on Some/Ok yields the payload; non-enum values pass through. */
    SimpleOsFreestandingEnumV1 some = {
        .hdr = { .type = HEAP_ENUM, .size = sizeof(SimpleOsFreestandingEnumV1) },
        .enum_id = 1u,
        .discriminant = 4053299545u,
        .payload = ENCODE_INT(17),
    };
    SimpleOsFreestandingEnumV1 ok = some;
    ok.enum_id = 0u;
    ok.discriminant = 2405352012u;
    CHECK(rt_unwrap_or_trap(ENCODE_PTR(&some)) == ENCODE_INT(17));
    CHECK(rt_unwrap_or_trap(ENCODE_PTR(&ok)) == ENCODE_INT(17));
    CHECK(rt_unwrap_or_trap(ENCODE_INT(9)) == ENCODE_INT(9));

    /* Allocation must keep succeeding once the first bookkeeping chunk is
     * full, and every struct it hands out must stay a VALID receiver: a live
     * struct reported invalid makes compiled code skip a legal field read. */
    static int64_t *filled[SIMPLEOS_FV_REGISTRY_CAP + 8u];
    unsigned filled_n = 0;
    for (unsigned i = 0; i < SIMPLEOS_FV_REGISTRY_CAP + 8u; ++i) {
        filled[i] = (int64_t *)rt_struct_alloc(8);
        if (!filled[i]) break;
        filled[i][0] = (int64_t)i;
        filled_n += 1;
    }
    CHECK(filled_n == SIMPLEOS_FV_REGISTRY_CAP + 8u);
    unsigned filled_valid = 0;
    for (unsigned i = 0; i < filled_n; ++i) {
        if (guarded_load_i64(filled[i], 0, &field) && field == (int64_t)i &&
            rt_struct_receiver_valid((RuntimeValue)(uintptr_t)filled[i], 8, 8) == 0) {
            filled_valid += 1;
        }
    }
    CHECK(filled_valid == filled_n);
    CHECK(guarded_load_i64(watch, 16, &field) && field == 0x1122334455667788);

    printf("freestanding value registry v1 selfcheck: %d checks passed\n", checks);
    return 0;
}
