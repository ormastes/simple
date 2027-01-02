/* P3 unit test: spl_free_batch_v1 empty struct-registry fast path and
 * non-empty unregister parity.
 *
 * Build (ASan catches leaks, double-free, and use-after-free):
 *   clang -O2 -fsanitize=address -g -DSIMPLE_RUNTIME_MEMORY_TESTING \
 *     -I src/runtime \
 *     test/01_unit/runtime/spl_free_batch_empty_registry_test.c \
 *     src/runtime/runtime_memory.c -lpthread
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

void* rt_struct_alloc(int64_t size);
uint8_t* rt_alloc(int64_t size);
void rt_free(uint8_t* ptr);
void spl_free_batch_v1(uint8_t** ptrs, size_t count);
int8_t rt_struct_receiver_valid(int64_t receiver, int64_t byte_offset, int64_t access_width);
int32_t rt_transient_raw_scope_begin(void);
int32_t rt_transient_raw_scope_end(void);
int64_t spl_struct_registry_write_locks_v1(void);

int main(void) {
    /* 1. Initial empty struct registry (cap == 0, len == 0):
     *    spl_free_batch_v1 must skip the struct-registry write lock AND still
     *    free every pointer cleanly. */
    uint8_t* batch1[64];
    for (size_t i = 0; i < 64; i++) {
        batch1[i] = (i % 8 == 0) ? NULL : rt_alloc(32);
        if (i % 8 != 0) {
            assert(batch1[i] != NULL);
            batch1[i][0] = (uint8_t)i;
        }
    }
    const int64_t locks0 = spl_struct_registry_write_locks_v1();
    spl_free_batch_v1(batch1, 64);
    assert(spl_struct_registry_write_locks_v1() == locks0);

    /* 2. Transient scope with only rt_alloc allocations (no rt_struct_alloc):
     *    scope-end reclaim must acquire 0 struct-registry write locks. */
    assert(rt_transient_raw_scope_begin() == 1);
    for (int i = 0; i < 1000; i++) {
        uint8_t* p = rt_alloc(24);
        assert(p != NULL);
        p[0] = (uint8_t)(i & 0xff);
    }
    const int64_t locks1 = spl_struct_registry_write_locks_v1();
    assert(rt_transient_raw_scope_end() == 1);
    assert(spl_struct_registry_write_locks_v1() == locks1);

    /* 3. Non-empty struct registry (with resize > 256 entries):
     *    spl_free_batch_v1 must unregister every struct in the batch, free all
     *    entries cleanly, and preserve unrelated live structs. */
    enum { STRUCT_BATCH = 320 };
    uint8_t* structs[STRUCT_BATCH];
    for (size_t i = 0; i < STRUCT_BATCH; i++) {
        structs[i] = (uint8_t*)rt_struct_alloc(32);
        assert(structs[i] != NULL);
        ((int64_t*)structs[i])[0] = (int64_t)i;
        assert(rt_struct_receiver_valid((int64_t)(uintptr_t)structs[i], 0, 8) == 1);
    }
    int64_t* survivor = (int64_t*)rt_struct_alloc(32);
    assert(survivor != NULL);
    survivor[0] = 0x12345;
    assert(rt_struct_receiver_valid((int64_t)(uintptr_t)survivor, 0, 8) == 1);

    const int64_t locks2 = spl_struct_registry_write_locks_v1();
    spl_free_batch_v1(structs, STRUCT_BATCH);
    assert(spl_struct_registry_write_locks_v1() == locks2 + 1);
    for (size_t i = 0; i < STRUCT_BATCH; i++) {
        assert(rt_struct_receiver_valid((int64_t)(uintptr_t)structs[i], 0, 8) == 0);
    }
    assert(rt_struct_receiver_valid((int64_t)(uintptr_t)survivor, 0, 8) == 1);
    assert(survivor[0] == 0x12345);

    /* Unregister the final survivor so rt_struct_alloc_cap > 0 and len == 0. */
    rt_free((uint8_t*)survivor);
    assert(rt_struct_receiver_valid((int64_t)(uintptr_t)survivor, 0, 8) == 0);

    /* 4. Previously-used but now-empty struct registry (cap > 0, len == 0):
     *    spl_free_batch_v1 must AGAIN skip the struct-registry write lock AND
     *    still free every pointer cleanly. */
    uint8_t* batch2[64];
    for (size_t i = 0; i < 64; i++) {
        batch2[i] = rt_alloc(48);
        assert(batch2[i] != NULL);
        batch2[i][0] = (uint8_t)(i ^ 0x5a);
    }
    const int64_t locks3 = spl_struct_registry_write_locks_v1();
    spl_free_batch_v1(batch2, 64);
    assert(spl_struct_registry_write_locks_v1() == locks3);

    printf("PASS spl_free_batch_empty_registry_test\n");
    return 0;
}
