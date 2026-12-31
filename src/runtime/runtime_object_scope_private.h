#ifndef SIMPLE_RUNTIME_OBJECT_SCOPE_PRIVATE_H
#define SIMPLE_RUNTIME_OBJECT_SCOPE_PRIVATE_H

#include <stdint.h>

/* A creation token of 1 belongs to the block. A negative token belongs to
 * the positive scope identity captured at creation. Zero belongs elsewhere. */
static inline int64_t spl_object_release_allowed(int64_t token, int64_t live_scope_id) {
    return token == 1 || (live_scope_id > 0 && token == -live_scope_id);
}

/* runtime_native.c: rt_free and rt_realloc (`moves`) on the header of a
 * registered object. 0 = keep the block, 1 = the block has no entry. */
#define SPL_OBJECT_ENTRY_REMOVED 2
int spl_object_entry_forget_v1(void* ptr, int moves);

/* runtime_memory.c: frees a raw block after spl_persistent_raw_unregister_v1. */
void spl_free_claimed_raw_v1(void* ptr);

#endif
