/* Selfcheck: the per-pointer type table (struct_type_registry_impl.h).
 *
 * Native code registers every value struct here, so the table holds one slot
 * per live struct.  With the 32-byte slots of rc.90/rc.91 it reached 1 GB (1.5 GB
 * while growing) in a mid-size native build:
 * native_build_rc91_doubles_memory_and_time_2026-12-31.
 *
 *   S1 a slot costs a pointer plus 32 bits; blocks of one type share a descriptor
 *   S2 every live pointer keeps its own (type, size, layout) through growth
 *   S3 unregistered pointers are gone and their slots are reused
 *   S4 a pointer registered again takes the new descriptor
 *   S5 the batch path shrinks the table, keeps the survivors, frees it when empty
 *   S6 a table that refills after being freed works
 *
 * Runs in scripts/check/check-c-runtime-selfchecks.shs. */
#if !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#include <windows.h>
#else
#include <pthread.h>
#endif
#include "../runtime_oom_private.h"

#define STRUCT_TYPE_REGISTRY_HASH(ptr) ((size_t)(((uint64_t)(ptr) * 0x9E3779B97F4A7C15ULL) >> 20))
#include "../struct_type_registry_impl.h"

static int failures = 0;
static void check(const char* name, int ok) {
    printf("  %s %s\n", ok ? "ok  " : "FAIL", name);
    if (!ok) failures++;
}

#define COUNT 200000
#define TYPES 1000
static void* ptr_of(size_t i) { return (void*)(uintptr_t)(0x100000u + i * 16u); }
static uint64_t type_of(size_t i) { return RT_BASIC_STRUCT_HEADER | (uint64_t)(i % TYPES + 1); }
static size_t bytes_of(size_t i) { return 8 * (i % TYPES % 13 + 1); }
static uint64_t layout_of(size_t i) { return ((uint64_t)(i % TYPES) << 3) | RT_STRUCT_LAYOUT_PRESENT_BIT; }

static int add(size_t i) {
    return rt_struct_type_register_ptr_full(ptr_of(i), type_of(i), bytes_of(i), layout_of(i));
}
static int holds(size_t i) {
    uint64_t type = 0, layout = 0;
    size_t bytes = 0;
    return rt_struct_type_lookup_ptr(ptr_of(i), &type) && type == type_of(i) &&
        rt_struct_value_lookup_info(ptr_of(i), &bytes, &layout) &&
        bytes == bytes_of(i) && layout == layout_of(i);
}

int main(void) {
    int ok = 1;
    for (size_t i = 0; i < COUNT; i++) ok &= add(i);
    for (size_t i = 0; i < COUNT; i++) ok &= holds(i);
    check("S2 all pointers keep their type, size and layout through growth",
        ok && rt_struct_type_len == COUNT);
    check("S1 a slot is a pointer plus 32 bits and descriptors are shared",
        RT_STRUCT_TYPE_SLOT_BYTES == sizeof(void*) + 4 && rt_struct_type_desc_len == TYPES);

    ok = 1;
    const size_t cap = rt_struct_type_cap;
    for (int round = 0; round < 5; round++) {
        for (size_t i = 0; i < COUNT; i += 2) rt_struct_type_unregister_ptr(ptr_of(i));
        for (size_t i = 0; i < COUNT; i++) ok &= holds(i) == (int)(i % 2);
        for (size_t i = 0; i < COUNT; i += 2) ok &= add(i);
        for (size_t i = 0; i < COUNT; i++) ok &= holds(i);
    }
    check("S3 freed pointers are gone and their slots are reused",
        ok && rt_struct_type_len == COUNT && rt_struct_type_cap == cap);

    uint64_t type = 0;
    size_t bytes = 0;
    ok = rt_struct_type_register_ptr(ptr_of(7), 42) && rt_struct_type_len == COUNT &&
        rt_struct_type_lookup_ptr(ptr_of(7), &type) && type == 42 &&
        !rt_struct_value_lookup_info(ptr_of(7), &bytes, NULL) && holds(6) && holds(8);
    check("S4 registering a pointer again replaces its descriptor", ok && add(7) && holds(7));

    ok = 1;
    for (size_t i = 100; i < COUNT; i += 100) {
        uint8_t* batch[100];
        for (size_t k = 0; k < 100; k++) batch[k] = (uint8_t*)ptr_of(i + k);
        rt_struct_type_unregister_batch(batch, 100);
    }
    for (size_t i = 0; i < COUNT; i++) ok &= holds(i) == (i < 100);
    ok = ok && rt_struct_type_cap <= 4096;
    uint8_t* rest[100];
    for (size_t k = 0; k < 100; k++) rest[k] = (uint8_t*)ptr_of(k);
    rt_struct_type_unregister_batch(rest, 100);
    check("S5 the batch path shrinks the table and keeps the survivors",
        ok && rt_struct_type_len == 0 && !holds(0));

    ok = 1;
    for (size_t i = 0; i < 5000; i++) ok &= add(i);
    for (size_t i = 0; i < 5000; i++) ok &= holds(i);
    for (size_t k = 0; k < 5000; k += 100) {
        for (size_t j = 0; j < 100; j++) rest[j] = (uint8_t*)ptr_of(k + j);
        rt_struct_type_unregister_batch(rest, 100);
    }
    ok = ok && rt_struct_type_len == 0;
    for (size_t i = 0; i < 5000; i++) ok &= add(i);
    for (size_t i = 0; i < 5000; i++) ok &= holds(i);
    check("S6 the table refills after being emptied",
        ok && rt_struct_type_len == 5000 && rt_struct_type_desc_len <= TYPES + 1);

    printf("RESULT: %s (%d failure(s))\n", failures ? "FAIL" : "PASS", failures);
    return failures ? 1 : 0;
}
