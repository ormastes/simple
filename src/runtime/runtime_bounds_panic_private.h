/* Private canonical C bounds failure body, shared by the complete intrinsic
 * owner and hosted strict typed reads. No cross-object dependency is needed. */
#ifndef SIMPLE_RUNTIME_BOUNDS_PANIC_PRIVATE_H
#define SIMPLE_RUNTIME_BOUNDS_PANIC_PRIVATE_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static inline void rt_bounds_panic_private(int64_t index, int64_t len) {
    fprintf(stderr, "error: semantic: array index out of bounds: index is %lld but length is %lld\n",
            (long long)index, (long long)len);
    exit(1);
}
#endif
