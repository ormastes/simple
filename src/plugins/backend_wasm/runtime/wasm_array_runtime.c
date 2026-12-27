/* Freestanding / WASI WebAssembly packed-byte array runtime (`wasm32`, `wasm64`).
 *
 * Provides the Simple array & `[u8]` runtime entry points emitted by MIR -> LLVM
 * when compiling for `wasm32-*` / `wasm64-*`:
 *   rt_array_new, rt_byte_array_new, rt_byte_array_new_len, rt_array_free,
 *   rt_array_len, rt_array_get, rt_array_set, rt_array_push, rt_array_pop,
 *   rt_typed_bytes_u8_push, rt_bytes_u8_at, rt_bytes_u8_set,
 *   rt_array_is_byte_packed, rt_array_clone, rt_array_copy.
 *
 * Byte-packed `[u8]` arrays (`WASM_ARRAY_FLAG_BYTES`, 0x08) store 1 byte per
 * element; `rt_array_clone` and `rt_array_copy` preserve the packed layout at
 * any length (with no 2^20 aliasing fallback) and preserve 8-byte tagged words
 * for unpacked arrays.
 *
 * Linked on demand by `compile_ir_to_wasm` (`llvm_backend_tools.spl`) with
 * `--gc-sections`, and compilable standalone on host with
 * `-DSIMPLE_WASM_ARRAY_RUNTIME_HOST_TEST` for deterministic self-checks. */

#include <stddef.h>
#include <stdint.h>

#define WASM_TAG_MASK       7ULL
#define WASM_TAG_INT        0ULL
#define WASM_TAG_HEAP       1ULL
#define WASM_NIL_VALUE      3LL
#define WASM_ENCODE_INT(v)  ((int64_t)((uint64_t)(int64_t)(v) << 3))
#define WASM_DECODE_INT(v)  ((int64_t)(v) >> 3)
#define WASM_IS_INT(v)      ((((uint64_t)(v)) & WASM_TAG_MASK) == WASM_TAG_INT)

#define WASM_HEAP_ARRAY         2u
#define WASM_ARRAY_FLAG_BYTES   0x08u

typedef struct {
    uint8_t  object_type;
    uint8_t  gc_flags;
    uint16_t reserved;
    uint32_t size;
} WasmHeapHeader;

typedef struct __attribute__((aligned(8))) {
    WasmHeapHeader hdr;
    uint64_t       len;
    uint64_t       cap;
    void          *items;
} WasmRuntimeArray;

#if defined(__wasm__)
extern unsigned char __heap_base;
static uintptr_t g_wasm_heap_cursor = 0;

static void *wasm_rt_alloc_aligned8(size_t size)
{
    if (size == 0) size = 8u;
    size_t aligned = (size + 7u) & ~(size_t)7u;
    if (aligned < size) return (void *)0;
    if (g_wasm_heap_cursor == 0) {
        uintptr_t base = (uintptr_t)&__heap_base;
        if (base < 8u) base = 8u;
        g_wasm_heap_cursor = (base + 7u) & ~(uintptr_t)7u;
    }
    uintptr_t next = g_wasm_heap_cursor + (uintptr_t)aligned;
    if (next < g_wasm_heap_cursor) return (void *)0;
    size_t cur_pages = __builtin_wasm_memory_size(0);
    uintptr_t limit = (uintptr_t)cur_pages * (uintptr_t)65536u;
    if (next > limit) {
        uintptr_t deficit = next - limit;
        size_t need_pages = (size_t)((deficit + 65535u) / 65536u);
        if (need_pages == 0) need_pages = 1u;
        size_t prev = __builtin_wasm_memory_grow(0, need_pages);
        if (prev == (size_t)-1) return (void *)0;
    }
    void *ptr = (void *)g_wasm_heap_cursor;
    g_wasm_heap_cursor = next;
    uint8_t *bytes = (uint8_t *)ptr;
    for (size_t i = 0; i < aligned; i++) bytes[i] = 0;
    return ptr;
}
#elif defined(SIMPLE_WASM_ARRAY_RUNTIME_HOST_TEST)
#ifndef SIMPLE_WASM_HOST_ARENA_BYTES
#define SIMPLE_WASM_HOST_ARENA_BYTES (16u * 1024u * 1024u)
#endif
static uint8_t g_wasm_host_arena[SIMPLE_WASM_HOST_ARENA_BYTES] __attribute__((aligned(8)));
static size_t g_wasm_host_offset = 8u;

static void *wasm_rt_alloc_aligned8(size_t size)
{
    if (size == 0) size = 8u;
    size_t aligned = (size + 7u) & ~(size_t)7u;
    if (aligned < size || aligned > SIMPLE_WASM_HOST_ARENA_BYTES - g_wasm_host_offset) {
        return (void *)0;
    }
    void *ptr = (void *)(g_wasm_host_arena + g_wasm_host_offset);
    g_wasm_host_offset += aligned;
    uint8_t *bytes = (uint8_t *)ptr;
    for (size_t i = 0; i < aligned; i++) bytes[i] = 0;
    return ptr;
}
#endif

#if defined(__wasm__) || defined(SIMPLE_WASM_ARRAY_RUNTIME_HOST_TEST)

static inline void *wasm_encode_array_handle(WasmRuntimeArray *a)
{
    return a ? (void *)((uintptr_t)a | (uintptr_t)WASM_TAG_HEAP)
             : (void *)(uintptr_t)WASM_NIL_VALUE;
}

static inline WasmRuntimeArray *wasm_decode_array_handle(void *handle)
{
    uintptr_t raw = (uintptr_t)handle;
    if (raw < 8u) return (WasmRuntimeArray *)0;
    uintptr_t tag = raw & (uintptr_t)WASM_TAG_MASK;
    if (tag != 0u && tag != (uintptr_t)WASM_TAG_HEAP) return (WasmRuntimeArray *)0;
    WasmRuntimeArray *a = (WasmRuntimeArray *)(raw & ~(uintptr_t)WASM_TAG_MASK);
    if (!a || a->hdr.object_type != WASM_HEAP_ARRAY) return (WasmRuntimeArray *)0;
    return a;
}

static inline int wasm_array_is_packed_bytes(const WasmRuntimeArray *a)
{
    return a && (a->hdr.gc_flags & WASM_ARRAY_FLAG_BYTES) != 0;
}

static inline int64_t wasm_raw_or_encoded_int(int64_t v)
{
    return WASM_IS_INT(v) ? WASM_DECODE_INT(v) : v;
}

static WasmRuntimeArray *wasm_alloc_word_array(uint64_t cap)
{
    if (cap == 0) cap = 4u;
    if (cap > ((size_t)-1) / sizeof(int64_t)) return (WasmRuntimeArray *)0;
    WasmRuntimeArray *a = (WasmRuntimeArray *)wasm_rt_alloc_aligned8(sizeof(WasmRuntimeArray));
    if (!a) return (WasmRuntimeArray *)0;
    int64_t *slots = (int64_t *)wasm_rt_alloc_aligned8((size_t)cap * sizeof(int64_t));
    if (!slots) return (WasmRuntimeArray *)0;
    for (uint64_t i = 0; i < cap; i++) slots[i] = WASM_NIL_VALUE;
    a->hdr.object_type = WASM_HEAP_ARRAY;
    a->hdr.gc_flags = 0;
    a->hdr.reserved = 0;
    a->hdr.size = (uint32_t)sizeof(WasmRuntimeArray);
    a->len = 0;
    a->cap = cap;
    a->items = (void *)slots;
    return a;
}

static WasmRuntimeArray *wasm_alloc_byte_array(uint64_t len, uint64_t cap)
{
    if (cap < len) cap = len;
    if (cap == 0) cap = 1u;
    if (cap > (uint64_t)((size_t)-16)) return (WasmRuntimeArray *)0;
    WasmRuntimeArray *a = (WasmRuntimeArray *)wasm_rt_alloc_aligned8(sizeof(WasmRuntimeArray));
    if (!a) return (WasmRuntimeArray *)0;
    uint8_t *bytes = (uint8_t *)wasm_rt_alloc_aligned8((size_t)cap);
    if (!bytes) return (WasmRuntimeArray *)0;
    a->hdr.object_type = WASM_HEAP_ARRAY;
    a->hdr.gc_flags = WASM_ARRAY_FLAG_BYTES;
    a->hdr.reserved = 0;
    a->hdr.size = (uint32_t)sizeof(WasmRuntimeArray);
    a->len = len;
    a->cap = cap;
    a->items = (void *)bytes;
    return a;
}

void *rt_array_new(int64_t cap_val)
{
    uint64_t cap = cap_val <= 0 ? 16u : (uint64_t)cap_val;
    return wasm_encode_array_handle(wasm_alloc_word_array(cap));
}

void *rt_byte_array_new(int64_t cap_val)
{
    uint64_t cap = cap_val <= 0 ? 16u : (uint64_t)cap_val;
    return wasm_encode_array_handle(wasm_alloc_byte_array(0u, cap));
}

void *rt_byte_array_new_len(int64_t len_val)
{
    if (len_val < 0) return (void *)(uintptr_t)WASM_NIL_VALUE;
    uint64_t n = (uint64_t)len_val;
    return wasm_encode_array_handle(wasm_alloc_byte_array(n, n > 0 ? n : 1u));
}

void rt_array_free(void *arr)
{
    (void)arr;
}

int64_t rt_array_len(void *arr)
{
    WasmRuntimeArray *a = wasm_decode_array_handle(arr);
    return a ? (int64_t)a->len : 0;
}

int64_t rt_array_is_byte_packed(void *arr)
{
    WasmRuntimeArray *a = wasm_decode_array_handle(arr);
    return wasm_array_is_packed_bytes(a) ? 1 : 0;
}

int64_t rt_bytes_u8_at(void *arr, int64_t idx)
{
    WasmRuntimeArray *a = wasm_decode_array_handle(arr);
    if (!a) return 0;
    int64_t i = idx;
    if (i < 0) i += (int64_t)a->len;
    if (i < 0 || (uint64_t)i >= a->len) return 0;
    if (wasm_array_is_packed_bytes(a)) {
        return (int64_t)((const uint8_t *)a->items)[i];
    }
    return wasm_raw_or_encoded_int(((const int64_t *)a->items)[i]) & 0xffLL;
}

int8_t rt_bytes_u8_set(void *arr, int64_t idx, int64_t val)
{
    WasmRuntimeArray *a = wasm_decode_array_handle(arr);
    if (!a) return 0;
    int64_t i = idx;
    if (i < 0) i += (int64_t)a->len;
    if (i < 0 || (uint64_t)i >= a->len) return 0;
    if (wasm_array_is_packed_bytes(a)) {
        ((uint8_t *)a->items)[i] = (uint8_t)((uint64_t)val & 0xffu);
    } else {
        ((int64_t *)a->items)[i] = WASM_ENCODE_INT(val & 0xffLL);
    }
    return 1;
}

int64_t rt_array_get(void *arr, int64_t idx)
{
    WasmRuntimeArray *a = wasm_decode_array_handle(arr);
    if (!a) return WASM_NIL_VALUE;
    int64_t i = idx;
    if (i < 0) i += (int64_t)a->len;
    if (i < 0 || (uint64_t)i >= a->len) return WASM_NIL_VALUE;
    if (wasm_array_is_packed_bytes(a)) {
        return WASM_ENCODE_INT((int64_t)((const uint8_t *)a->items)[i]);
    }
    return ((const int64_t *)a->items)[i];
}

void rt_array_set(void *arr, int64_t idx, int64_t val)
{
    WasmRuntimeArray *a = wasm_decode_array_handle(arr);
    if (!a) return;
    int64_t i = idx;
    if (i < 0) i += (int64_t)a->len;
    if (i < 0 || (uint64_t)i >= a->len) return;
    if (wasm_array_is_packed_bytes(a)) {
        ((uint8_t *)a->items)[i] = (uint8_t)((uint64_t)wasm_raw_or_encoded_int(val) & 0xffu);
    } else {
        ((int64_t *)a->items)[i] = val;
    }
}

int8_t rt_array_push(void *arr, int64_t val)
{
    WasmRuntimeArray *a = wasm_decode_array_handle(arr);
    if (!a) return 0;
    if (wasm_array_is_packed_bytes(a)) {
        if (a->len >= a->cap) {
            uint64_t new_cap = a->cap ? a->cap * 2u : 16u;
            if (new_cap <= a->cap || new_cap > (uint64_t)((size_t)-16)) return 0;
            uint8_t *grown = (uint8_t *)wasm_rt_alloc_aligned8((size_t)new_cap);
            if (!grown) return 0;
            const uint8_t *old_bytes = (const uint8_t *)a->items;
            for (uint64_t i = 0; i < a->len; i++) grown[i] = old_bytes[i];
            a->items = (void *)grown;
            a->cap = new_cap;
        }
        ((uint8_t *)a->items)[a->len++] = (uint8_t)((uint64_t)wasm_raw_or_encoded_int(val) & 0xffu);
        return 1;
    }
    if (a->len >= a->cap) {
        uint64_t new_cap = a->cap ? a->cap * 2u : 16u;
        if (new_cap <= a->cap || new_cap > ((size_t)-1) / sizeof(int64_t)) return 0;
        int64_t *grown = (int64_t *)wasm_rt_alloc_aligned8((size_t)new_cap * sizeof(int64_t));
        if (!grown) return 0;
        const int64_t *old_slots = (const int64_t *)a->items;
        for (uint64_t i = 0; i < a->len; i++) grown[i] = old_slots[i];
        for (uint64_t i = a->len; i < new_cap; i++) grown[i] = WASM_NIL_VALUE;
        a->items = (void *)grown;
        a->cap = new_cap;
    }
    ((int64_t *)a->items)[a->len++] = val;
    return 1;
}

int8_t rt_typed_bytes_u8_push(void *arr, int64_t val)
{
    return rt_array_push(arr, WASM_ENCODE_INT(val & 0xffLL));
}

int64_t rt_array_pop(void *arr)
{
    WasmRuntimeArray *a = wasm_decode_array_handle(arr);
    if (!a || a->len == 0) return WASM_NIL_VALUE;
    a->len--;
    if (wasm_array_is_packed_bytes(a)) {
        uint8_t b = ((uint8_t *)a->items)[a->len];
        ((uint8_t *)a->items)[a->len] = 0;
        return WASM_ENCODE_INT((int64_t)b);
    }
    int64_t v = ((int64_t *)a->items)[a->len];
    ((int64_t *)a->items)[a->len] = WASM_NIL_VALUE;
    return v;
}

void *rt_array_clone(void *arr)
{
    WasmRuntimeArray *src = wasm_decode_array_handle(arr);
    if (!src || src->len > src->cap) return (void *)(uintptr_t)WASM_NIL_VALUE;
    if (wasm_array_is_packed_bytes(src)) {
        WasmRuntimeArray *dst = wasm_alloc_byte_array(src->len, src->len > 0 ? src->len : 1u);
        if (!dst) return (void *)(uintptr_t)WASM_NIL_VALUE;
        uint8_t *dst_bytes = (uint8_t *)dst->items;
        const uint8_t *src_bytes = (const uint8_t *)src->items;
        for (uint64_t i = 0; i < src->len; i++) dst_bytes[i] = src_bytes[i];
        return wasm_encode_array_handle(dst);
    }
    WasmRuntimeArray *dst = wasm_alloc_word_array(src->len > 0 ? src->len : 1u);
    if (!dst) return (void *)(uintptr_t)WASM_NIL_VALUE;
    int64_t *dst_slots = (int64_t *)dst->items;
    const int64_t *src_slots = (const int64_t *)src->items;
    for (uint64_t i = 0; i < src->len; i++) dst_slots[i] = src_slots[i];
    dst->len = src->len;
    return wasm_encode_array_handle(dst);
}

void *rt_array_copy(void *arr)
{
    WasmRuntimeArray *src = wasm_decode_array_handle(arr);
    if (!src) return arr;
    return rt_array_clone(arr);
}

#else
typedef int spl_wasm_array_runtime_unused_tu_t;
#endif
