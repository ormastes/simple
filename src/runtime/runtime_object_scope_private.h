#ifndef SIMPLE_RUNTIME_OBJECT_SCOPE_PRIVATE_H
#define SIMPLE_RUNTIME_OBJECT_SCOPE_PRIVATE_H

#include <stdint.h>

/* A creation token of 1 belongs to the block. A negative token belongs to
 * the positive scope identity captured at creation. Zero belongs elsewhere. */
static inline int64_t spl_object_release_allowed(int64_t token, int64_t live_scope_id) {
    return token == 1 || (live_scope_id > 0 && token == -live_scope_id);
}

#endif
