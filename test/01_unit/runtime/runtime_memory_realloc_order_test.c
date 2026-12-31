/* rt_realloc gives the old address back to the allocator, and another thread
 * may get and register it before rt_realloc goes on. The registry entry of that
 * new block must survive. The allocator below makes exactly that happen: its
 * realloc hands the old address to an rt_alloc before it returns. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void* handed_back = NULL;
static int armed = 0;
static void* test_realloc(void* old, size_t size);
static void* test_calloc(size_t count, size_t size) {
    void* block = handed_back;
    if (!block) return calloc(count, size);
    handed_back = NULL;
    return memset(block, 0, count * size);
}
#define realloc test_realloc
#define calloc test_calloc
#include "runtime_memory.c"
#undef calloc
#undef realloc

static uint8_t* other = NULL;
static void* test_realloc(void* old, size_t size) {
    if (!armed) return realloc(old, size);
    armed = 0;
    void* next = malloc(size);
    if (!next) return NULL;
    memcpy(next, old, 48);
    handed_back = old;
    other = rt_alloc(48);
    return next;
}

#define CHECK(c) do { \
    if (!(c)) { fprintf(stderr, "FAIL line %d: %s\n", __LINE__, #c); return 1; } \
} while (0)

int main(void) {
    uint8_t* block = rt_alloc(48);
    uint8_t* const old = block;
    block[47] = 0x5A;
    armed = 1;
    block = (uint8_t*)rt_realloc(block, 200);
    CHECK(block != NULL && block[47] == 0x5A && other == old);
    CHECK(spl_raw_block_scope_owner_v1((uintptr_t)block) == 0);
    CHECK(spl_raw_block_scope_owner_v1((uintptr_t)other) == 0);
    rt_free(other);
    rt_free(block);
    CHECK(spl_raw_block_scope_owner_v1((uintptr_t)old) == -1);
    puts("PASS runtime_memory_realloc_order_test");
    return 0;
}
