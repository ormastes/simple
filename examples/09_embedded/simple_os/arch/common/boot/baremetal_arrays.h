/* Arrays shared by the 32-bit boot runtimes (arm32, x86_32, riscv32).
 *
 * The header never moves: a program holds its address in every variable that names the
 * array, and self-hosted compilers ignore what rt_array_push returns. Growth replaces
 * the block of items. These offsets are also in the Simple core runtimes of the three
 * architectures (kernel/arch/<arch>).
 *
 * Packed `[u8]` arrays keep `hdr.type == HEAP_ARRAY` (2) and mark `hdr.size` as
 * `BAREMETAL_ARRAY_BYTE_PACKED_SIZE` (`sizeof(RuntimeArray) + 1`, 25 bytes), while
 * unpacked arrays always have `hdr.size == sizeof(RuntimeArray)` (24 bytes). Like
 * unpacked arrays, packed byte blocks place the 8-byte owner back-pointer word right
 * before `items`, followed by `cap` raw bytes (1 byte per element).
 *
 * Include this once, after HeapHeader, the tag macros and rt_heap_exhausted are declared.
 * Define ARRAY_ALLOC first if the runtime does not allocate with malloc, ARRAY_CAPACITY
 * if rt_array_new gets a tagged capacity, and ARRAY_EQUAL if the runtime can compare
 * two values. An allocation that does not fit ends in rt_heap_exhausted. */
#ifndef SIMPLEOS_BAREMETAL_ARRAYS_H
#define SIMPLEOS_BAREMETAL_ARRAYS_H

#include <stddef.h>
#include <stdint.h>

#ifndef ARRAY_ALLOC
#define ARRAY_ALLOC(size) malloc(size)
#endif
#ifndef ARRAY_CAPACITY
#define ARRAY_CAPACITY(value) (value)
#endif

typedef struct {
    HeapHeader    hdr;
    uint32_t      len;
    uint32_t      cap;
    RuntimeValue *items;
} __attribute__((aligned(8))) RuntimeArray;
_Static_assert(offsetof(RuntimeArray, items) == 16, "the Simple core runtimes read the items pointer at 16");
_Static_assert(sizeof(void *) == 4, "this layout belongs to the 32-bit runtimes");

#define BAREMETAL_ARRAY_BYTE_PACKED_SIZE ((uint32_t)sizeof(RuntimeArray) + 1u)

/* For arm32 and x86_32 the Rust seed emits accesses to items that follow the header. The
 * linker scripts of these two refuse a kernel that has this symbol and not
 * simpleos_compiler_is_self_hosted, which only a build script for self-hosted compilers
 * defines. See arch/README.md. The symbol is absolute: --gc-sections keeps it. */
__asm__(".globl simpleos_array_items_by_pointer\n.set simpleos_array_items_by_pointer, 1\n");

static inline int array_is_byte_packed(const RuntimeArray *a)
{
    return a && a->hdr.type == HEAP_ARRAY && a->hdr.size == BAREMETAL_ARRAY_BYTE_PACKED_SIZE;
}

static inline uint8_t *array_byte_items(RuntimeArray *a)
{
    return (uint8_t *)(void *)a->items;
}

static inline const uint8_t *array_byte_items_const(const RuntimeArray *a)
{
    return (const uint8_t *)(const void *)a->items;
}

static inline RuntimeValue array_encode_byte_int(uint8_t b)
{
    return (RuntimeValue)((uint64_t)b << 3);
}

static inline uint8_t array_decode_byte_val(RuntimeValue val)
{
    uint64_t raw = (uint64_t)val;
    int64_t decoded = ((raw & 7ULL) == 0ULL) ? ((int64_t)raw >> 3) : (int64_t)raw;
    return (uint8_t)((uint64_t)decoded & 0xffu);
}

static RuntimeArray *array_ptr(uintptr_t value)
{
    RuntimeArray *a = IS_HEAP(value) ? (RuntimeArray *)DECODE_PTR(value) : (RuntimeArray *)0;
    return a && a->hdr.type == HEAP_ARRAY ? a : (RuntimeArray *)0;
}

/* The word before the items holds the address of the header, for code that has only the
 * address of the items. */
static RuntimeValue *array_items_new(RuntimeArray *owner, uint32_t cap)
{
    if (cap > 0x0FFFFFFFu) rt_heap_exhausted((size_t)-1);
    RuntimeValue *items = (RuntimeValue *)ARRAY_ALLOC(((size_t)cap + 1) * sizeof(RuntimeValue)) + 1;
    items[-1] = (RuntimeValue)(uintptr_t)owner;
    for (uint32_t i = 0; i < cap; i++) items[i] = NIL_VALUE;
    return items;
}

static uint8_t *byte_items_new(RuntimeArray *owner, uint32_t cap)
{
    if (cap == 0) cap = 1u;
    if (cap > 0x3FFFFFF0u) rt_heap_exhausted((size_t)-1);
    RuntimeValue *header_word = (RuntimeValue *)ARRAY_ALLOC(sizeof(RuntimeValue) + (size_t)cap);
    header_word[0] = (RuntimeValue)(uintptr_t)owner;
    uint8_t *bytes = (uint8_t *)(void *)(header_word + 1);
    for (uint32_t i = 0; i < cap; i++) bytes[i] = 0;
    return bytes;
}

static RuntimeArray *array_new(uint32_t cap)
{
    RuntimeArray *a = (RuntimeArray *)ARRAY_ALLOC(sizeof(RuntimeArray));
    a->hdr.type = HEAP_ARRAY;
    a->hdr.size = (uint32_t)sizeof(RuntimeArray);
    a->len = 0;
    a->cap = cap;
    a->items = array_items_new(a, cap);
    return a;
}

static RuntimeArray *byte_array_new_with_len(uint32_t len, uint32_t cap)
{
    if (cap < len) cap = len;
    if (cap == 0) cap = 1u;
    RuntimeArray *a = (RuntimeArray *)ARRAY_ALLOC(sizeof(RuntimeArray));
    a->hdr.type = HEAP_ARRAY;
    a->hdr.size = BAREMETAL_ARRAY_BYTE_PACKED_SIZE;
    a->len = len;
    a->cap = cap;
    a->items = (RuntimeValue *)(void *)byte_items_new(a, cap);
    return a;
}

static inline RuntimeValue array_elem_get_tagged(const RuntimeArray *a, uint32_t i)
{
    if (array_is_byte_packed(a)) {
        return array_encode_byte_int(array_byte_items_const(a)[i]);
    }
    return a->items[i];
}

static inline void array_elem_set_tagged(RuntimeArray *a, uint32_t i, RuntimeValue value)
{
    if (array_is_byte_packed(a)) {
        array_byte_items(a)[i] = array_decode_byte_val(value);
    } else {
        a->items[i] = value;
    }
}

static void array_append(RuntimeArray *a, RuntimeValue value)
{
    if (array_is_byte_packed(a)) {
        if (a->len >= a->cap) {
            uint32_t cap = a->cap ? a->cap * 2u : 64u;
            if (cap <= a->cap) rt_heap_exhausted((size_t)-1);
            uint8_t *bytes = byte_items_new(a, cap);
            const uint8_t *old_bytes = array_byte_items_const(a);
            for (uint32_t i = 0; i < a->len; i++) bytes[i] = old_bytes[i];
            a->items = (RuntimeValue *)(void *)bytes;
            a->cap = cap;
        }
        array_byte_items(a)[a->len++] = array_decode_byte_val(value);
        return;
    }
    if (a->len >= a->cap) {
        uint32_t cap = a->cap ? a->cap * 2 : 64;
        RuntimeValue *items = array_items_new(a, cap);
        for (uint32_t i = 0; i < a->len; i++) items[i] = a->items[i];
        a->items = items;
        a->cap = cap;
    }
    a->items[a->len++] = value;
}

/* Compiled code passes an array as a pointer: 4 bytes. */
RuntimeValue rt_array_new(RuntimeValue cap_val)
{
    int64_t cap = (int64_t)ARRAY_CAPACITY(cap_val);
    if (cap < 0 || cap > 0x0FFFFFFF) rt_heap_exhausted((size_t)-1);
    return ENCODE_PTR(array_new(cap < 64 ? 64 : (uint32_t)cap));
}

__attribute__((weak))
RuntimeValue rt_byte_array_new_len(int64_t len_val)
{
    if (len_val < 0 || len_val > 0x3FFFFFF0LL) return NIL_VALUE;
    uint32_t n = (uint32_t)len_val;
    return ENCODE_PTR(byte_array_new_with_len(n, n > 0 ? n : 1u));
}

__attribute__((weak))
int64_t rt_array_is_byte_packed(uintptr_t arr)
{
    RuntimeArray *a = array_ptr(arr);
    return array_is_byte_packed(a) ? 1 : 0;
}

__attribute__((weak))
int8_t rt_bytes_u8_set(uintptr_t arr, int64_t idx, int64_t val)
{
    RuntimeArray *a = array_ptr(arr);
    if (!a) return 0;
    int64_t i = idx;
    if (i < 0) i += (int64_t)a->len;
    if (i < 0 || i >= (int64_t)a->len) return 0;
    if (array_is_byte_packed(a)) {
        array_byte_items(a)[(uint32_t)i] = (uint8_t)((uint64_t)val & 0xffu);
    } else {
        a->items[(uint32_t)i] = array_encode_byte_int((uint8_t)((uint64_t)val & 0xffu));
    }
    return 1;
}

RuntimeValue rt_array_clone(uintptr_t arr)
{
    RuntimeArray *a = array_ptr(arr);
    if (!a || a->len > a->cap) return NIL_VALUE;
    if (array_is_byte_packed(a)) {
        RuntimeArray *dst = byte_array_new_with_len(a->len, a->len > 0 ? a->len : 1u);
        uint8_t *dst_bytes = array_byte_items(dst);
        const uint8_t *src_bytes = array_byte_items_const(a);
        for (uint32_t i = 0; i < a->len; i++) dst_bytes[i] = src_bytes[i];
        return ENCODE_PTR(dst);
    }
    RuntimeArray *dst = array_new(a->len > 0 ? a->len : 1u);
    for (uint32_t i = 0; i < a->len; i++) dst->items[i] = a->items[i];
    dst->len = a->len;
    return ENCODE_PTR(dst);
}

/* The array itself, which the caller can keep or ignore. */
RuntimeValue rt_array_push(uintptr_t arr, RuntimeValue val)
{
    RuntimeArray *a = array_ptr(arr);
    if (!a) return NIL_VALUE;
    array_append(a, val);
    return ENCODE_PTR(a);
}

RuntimeValue rt_array_len(uintptr_t arr)
{
    RuntimeArray *a = array_ptr(arr);
    return a ? (RuntimeValue)a->len : 0;
}

/* The next three follow the hosted runtime (src/runtime/runtime_native.c of the simple
 * repository). The index is plain and the value is tagged. For these the compiler passes
 * the array as 8 bytes; the upper half has no meaning. */
RuntimeValue rt_array_remove(RuntimeValue arr, RuntimeValue index)
{
    RuntimeArray *a = array_ptr((uintptr_t)arr);
    if (!a || (int64_t)index < 0 || (int64_t)index >= a->len) return NIL_VALUE;
    uint32_t idx = (uint32_t)index;
    RuntimeValue removed = array_elem_get_tagged(a, idx);
    a->len--;
    if (array_is_byte_packed(a)) {
        uint8_t *bytes = array_byte_items(a);
        for (uint32_t i = idx; i < a->len; i++) bytes[i] = bytes[i + 1];
        bytes[a->len] = 0;
    } else {
        for (uint32_t i = idx; i < a->len; i++) a->items[i] = a->items[i + 1];
        a->items[a->len] = NIL_VALUE;
    }
    return removed;
}

int8_t rt_array_insert(RuntimeValue arr, RuntimeValue index, RuntimeValue value)
{
    RuntimeArray *a = array_ptr((uintptr_t)arr);
    if (!a || (int64_t)index < 0 || (int64_t)index > a->len) return 0;
    uint32_t idx = (uint32_t)index;
    array_append(a, value);
    if (array_is_byte_packed(a)) {
        uint8_t *bytes = array_byte_items(a);
        for (uint32_t i = a->len - 1; i > idx; i--) bytes[i] = bytes[i - 1];
        bytes[idx] = array_decode_byte_val(value);
    } else {
        for (uint32_t i = a->len - 1; i > idx; i--) a->items[i] = a->items[i - 1];
        a->items[idx] = value;
    }
    return 1;
}

/* `.slice` on a list: a new array. Self-hosted compilers call rt_slice for it, the Rust
 * seed rt_slice_text_bytes; the runtimes hand a list from both names to this function.
 * A negative index counts from the end, and nil is the answer for anything but an array. */
RuntimeValue simpleos_array_slice(RuntimeValue arr, RuntimeValue start, RuntimeValue end, RuntimeValue step)
{
    RuntimeArray *a = array_ptr((uintptr_t)arr);
    int64_t from = (int64_t)start, to = (int64_t)end, by = (int64_t)step;
    if (!a || by < 1) return NIL_VALUE;
    if (from < 0) from += a->len;
    if (to < 0) to += a->len;
    if (from < 0) from = 0;
    if (to > a->len) to = a->len;
    if (array_is_byte_packed(a)) {
        uint32_t count = 0;
        for (int64_t p = from; p < to;) {
            count++;
            if (by >= to - p) break;
            p += by;
        }
        RuntimeArray *out = byte_array_new_with_len(count, count > 0 ? count : 1u);
        uint8_t *dst = array_byte_items(out);
        const uint8_t *src = array_byte_items_const(a);
        uint32_t w = 0;
        while (from < to) {
            dst[w++] = src[(uint32_t)from];
            if (by >= to - from) break;
            from += by;
        }
        return ENCODE_PTR(out);
    }
    RuntimeArray *out = array_new(by == 1 && from < to ? (uint32_t)(to - from) : 0);
    while (from < to) {
        array_append(out, a->items[(uint32_t)from]);
        if (by >= to - from) break;
        from += by;
    }
    return ENCODE_PTR(out);
}

#ifdef ARRAY_EQUAL
RuntimeValue rt_array_last_index_of(RuntimeValue arr, RuntimeValue value)
{
    RuntimeArray *a = array_ptr((uintptr_t)arr);
    for (uint32_t i = a ? a->len : 0; i > 0; i--)
        if (ARRAY_EQUAL(array_elem_get_tagged(a, i - 1), value)) return (RuntimeValue)(i - 1);
    return (RuntimeValue)-1;
}
#endif

#endif
