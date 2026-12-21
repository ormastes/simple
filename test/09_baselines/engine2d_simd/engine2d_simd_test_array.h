#ifndef ENGINE2D_SIMD_TEST_ARRAY_H
#define ENGINE2D_SIMD_TEST_ARRAY_H

/* Standalone fixtures include the production dispatch unit. COFF linkers
 * can require its array symbols even for kernels using only raw rows. */
#include <stdint.h>
#include <stdlib.h>
#include "runtime.h"

SplArray* rt_array_new_uninit(int64_t cap) {
    if (cap < 0 || (uint64_t)cap > SIZE_MAX / sizeof(int64_t)) return NULL;
    SplArray *a = calloc(1, sizeof(*a));
    if (!a) return NULL;
    if (cap > 0) {
        /* The kernels store one tagged 64-bit word per pixel. */
        a->items = malloc((size_t)cap * sizeof(int64_t));
        if (!a->items) {
            free(a);
            return NULL;
        }
    }
    a->cap = cap;
    return a;
}

int64_t rt_array_len(SplArray* a) { return a->len; }
int64_t rt_array_header_ptr(SplArray* a) { return (int64_t)(intptr_t)a; }
int8_t rt_array_set_len_known(int64_t header, int64_t len) {
    SplArray *a = (SplArray*)(intptr_t)header;
    if (len < 0 || len > a->cap) return 0;
    a->len = len;
    return 1;
}
int64_t rt_array_data_ptr(SplArray* a) { return (int64_t)(intptr_t)a->items; }
int rt_array_is_byte_packed(SplArray* a) { (void)a; return 0; }
void* rt_alloc(int64_t size) { return malloc((size_t)size); }

#endif
