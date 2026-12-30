/* Host self-check for x86_64 baremetal rt_string_free and rt_value_to_string.
 * Compiled against the real function bodies extracted from baremetal_stubs.c. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void *malloc(size_t sz);
extern void free(void *p);
extern RuntimeValue rt_string_new(RuntimeValue data, RuntimeValue len_val);
extern RuntimeValue rt_string_from_cstr(const char *cstr);
extern RuntimeValue rt_string_new_literal(uintptr_t ptr, RuntimeValue len_val);
extern int64_t rt_string_free(RuntimeValue value);
extern RuntimeValue rt_value_to_string(RuntimeValue val);
extern int64_t rt_heap_registry_count(void);
extern int64_t rt_heap_aux_live_bytes(void);

static int _is_str_eq(RuntimeValue v, const char *expected)
{
    if (!IS_HEAP(v)) return 0;
    RuntimeString *s = (RuntimeString *)DECODE_PTR(v);
    if (!s || s->hdr.object_type != HEAP_STRING) return 0;
    size_t len = strlen(expected);
    return s->len == len && memcmp(s->data, expected, len) == 0 && s->data[len] == '\0';
}

int main(void)
{
    /* 1. Fresh heap string is freed once (1) and double-free is refused (0). */
    int64_t objs_before = rt_heap_registry_count();
    RuntimeValue s1 = rt_string_from_cstr("hello kernel");
    assert(IS_HEAP(s1));
    assert(_is_str_eq(s1, "hello kernel"));
    assert(rt_heap_registry_count() == objs_before + 1);
    assert(rt_string_free(s1) == 1);
    assert(rt_heap_registry_count() == objs_before);
    assert(rt_string_free(s1) == 0);
    assert(rt_heap_registry_count() == objs_before);

    /* 2. Shared empty string "" is immortal and refused (0). */
    RuntimeValue empty1 = rt_string_new(0, 0);
    RuntimeValue empty2 = rt_string_from_cstr("");
    assert(empty1 == empty2);
    assert(IS_HEAP(empty1));
    assert(rt_string_free(empty1) == 0);
    assert(rt_string_free(empty2) == 0);
    assert(_is_str_eq(empty1, ""));

    /* 3. Single-byte text_letter is immortal and refused (0). */
    RuntimeValue ch1 = rt_string_new((RuntimeValue)(uintptr_t)"A", 1);
    RuntimeValue ch2 = rt_string_from_cstr("A");
    assert(ch1 == ch2);
    assert(is_text_letter(DECODE_PTR(ch1)));
    assert(rt_string_free(ch1) == 0);
    assert(_is_str_eq(ch1, "A"));

    /* 4. Interned literal cached by rt_string_new_literal is pinned and refused (0). */
    static const char lit[] = "cached literal";
    RuntimeValue l1 = rt_string_new_literal((uintptr_t)lit, (RuntimeValue)(sizeof(lit) - 1));
    RuntimeValue l2 = rt_string_new_literal((uintptr_t)lit, (RuntimeValue)(sizeof(lit) - 1));
    assert(l1 == l2);
    assert(rt_string_free(l1) == 0);
    assert(_is_str_eq(l1, "cached literal"));
    assert(rt_string_new_literal((uintptr_t)lit, (RuntimeValue)(sizeof(lit) - 1)) == l1);

    /* 5. rt_value_to_string(s) returns a distinct copy for len > 1, so freeing
     *    the temporary leaves the caller's string valid and readable. */
    RuntimeValue orig = rt_string_from_cstr("caller owns this");
    RuntimeValue tmp = rt_value_to_string(orig);
    assert(tmp != orig);
    assert(_is_str_eq(tmp, "caller owns this"));
    assert(rt_string_free(tmp) == 1);
    assert(_is_str_eq(orig, "caller owns this"));
    assert(rt_string_free(orig) == 1);
    assert(rt_string_free(orig) == 0);

    /* 6. rt_value_to_string on "" and 1-char returns immortal values safely. */
    RuntimeValue tmp_empty = rt_value_to_string(empty1);
    assert(tmp_empty == empty1);
    assert(rt_string_free(tmp_empty) == 0);
    assert(_is_str_eq(empty1, ""));

    RuntimeValue tmp_ch = rt_value_to_string(ch1);
    assert(tmp_ch == ch1);
    assert(rt_string_free(tmp_ch) == 0);
    assert(_is_str_eq(ch1, "A"));

    /* 7. Non-string heap object, tagged int, nil, bool, raw address are refused (0). */
    HeapHeader *arr = (HeapHeader *)rt_object_alloc(sizeof(RuntimeArray));
    arr->type = HEAP_ARRAY;
    arr->size = sizeof(RuntimeArray);
    RuntimeValue arr_v = ENCODE_PTR(arr);
    assert(rt_string_free(arr_v) == 0);
    free(arr);

    assert(rt_string_free(0) == 0);
    assert(rt_string_free(NIL_VALUE) == 0);
    assert(rt_string_free(TRUE_VALUE) == 0);
    assert(rt_string_free(FALSE_VALUE) == 0);
    assert(rt_string_free(ENCODE_INT(42)) == 0);
    assert(rt_string_free((RuntimeValue)(uintptr_t)lit) == 0);

    puts("PASS x86_64 rt_string_free");
    return 0;
}
