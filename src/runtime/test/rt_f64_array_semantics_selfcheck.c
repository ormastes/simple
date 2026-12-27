#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_f64_array_semantics_selfcheck is POSIX-only; no Windows build"); return 77; }
#else
/* A packed [f64] array (raw doubles in `data`, RT_CORE_ARRAY_FLAG_F64_PACKED)
 * must be indistinguishable from the boxed [f64] array it replaces, except
 * that a non-float store traps.
 * Plan: doc/03_plan/compiler/native_codegen/unboxed_f64_array_storage.md
 *
 * A missed element-access site would read double bits as a tagged word and
 * may follow them as a heap pointer, so this file runs EVERY generic array
 * entry point over a packed array and over a boxed array holding the same
 * doubles, and compares the canonical rendering of the result and of the
 * receiver afterwards (floats are rendered by bit pattern, so NaN payloads,
 * -0.0, +/-inf and subnormals must survive bit-exact).
 *
 * Checks:
 *   1. typed accessors: bit-exact round trip, negative index, out of bounds,
 *      a boxed array reaching the typed lane, a packed array reaching the
 *      [i64] typed lane (no memory unsafety);
 *   2. every generic op, packed vs boxed, over five value sets;
 *   3. aliasing: a write through one handle is visible through the other,
 *      a value read before a write does not change;
 *   4. a string, an integer, nil and a bool stored through every generic
 *      writer trap, and the array is unchanged when the trap fires;
 *   5. accounting: raw stores allocate nothing, the registry count moves by
 *      one per array, deep free / rc release / transient scope reclaim work;
 *   6. data-pointer consumers see raw doubles; two threads each own a packed
 *      array.
 *
 * -DRT_F64_SELFCHECK_BOXED_ONLY builds the characterisation half alone (the
 * boxed results pinned in check_boxed_characterisation), which is green on a
 * runtime that has no packed lane.
 *
 * Build + run (from the repo root):
 *   clang -std=gnu11 -O1 -o /tmp/rtf64 src/runtime/test/rt_f64_array_semantics_selfcheck.c \
 *       -lm -lpthread -Wl,--unresolved-symbols=ignore-all && /tmp/rtf64
 */
#include "../runtime_native.c"
#include <pthread.h>
#include <sys/wait.h>

static int failures = 0;
#define CHECK(cond, ...) do { if (!(cond)) { failures++; \
    fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__); fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); } } while (0)

static double from_bits(uint64_t bits) { double d; memcpy(&d, &bits, sizeof d); return d; }
static uint64_t to_bits(double d) { uint64_t b; memcpy(&b, &d, sizeof b); return b; }
static int64_t V(SplArray* a) { return (int64_t)(uintptr_t)a; }
static SplArray* A(int64_t v) { return (SplArray*)(uintptr_t)v; }
static int64_t text(const char* s) { return rt_string_new((const uint8_t*)s, strlen(s)); }

/* Trap observation. The trap ends the process through exit(); a child arms
 * `trap_watch` before the store that must trap, and this exit hook verifies
 * that the array still holds exactly the armed bits and reports through the
 * status. A child whose store did not trap leaves through _exit(0), which
 * runs no hook. */
static SplArray* trap_watch = NULL;
static uint64_t trap_bits[16];
static int64_t trap_len = 0;
static int64_t generic_bits_at(SplArray* a, int64_t i, uint64_t* out);
static void trap_exit_hook(void) {
    if (!trap_watch) return;
    int ok = rt_array_len(trap_watch) == trap_len;
    for (int64_t i = 0; ok && i < trap_len; i++) {
        uint64_t bits = 0;
        ok = generic_bits_at(trap_watch, i, &bits) && bits == trap_bits[i];
    }
    _exit(ok ? 42 : 43);
}
static void arm_trap(SplArray* a, const double* values, int n) {
    trap_len = n;
    for (int i = 0; i < n; i++) memcpy(&trap_bits[i], &values[i], sizeof trap_bits[i]);
    fclose(stderr); /* the trap's message is expected */
    atexit(trap_exit_hook);
    trap_watch = a;
}

static const uint64_t NAN_PAYLOAD = 0x7ff8dead0000beefULL;
static const uint64_t NEG_ZERO = 0x8000000000000000ULL;
static const uint64_t SUBNORMAL = 0x0000000000000001ULL;
/* A subnormal whose bit pattern is shaped like a heap-tagged pointer. */
static const uint64_t POINTER_SHAPED = 0x0000aaaab0c0d001ULL;

typedef struct { const char* name; int n; double v[12]; } ValueSet;
static ValueSet sets[5];
static void init_sets(void) {
    sets[0] = (ValueSet){ "specials", 9, { 1.5, from_bits(NEG_ZERO), 0.0, from_bits(NAN_PAYLOAD),
        INFINITY, -INFINITY, from_bits(SUBNORMAL), 3.25, 1.5 } };
    sets[1] = (ValueSet){ "ordered", 7, { 4.0, -2.5, 1e300, 3.25, -1e-300, 0.5, 3.25 } };
    sets[2] = (ValueSet){ "empty", 0, { 0 } };
    sets[3] = (ValueSet){ "single", 1, { from_bits(POINTER_SHAPED) } };
    sets[4] = (ValueSet){ "integral", 5, { 1.0, 2.0, 3.0, 4.0, 5.0 } };
}

static SplArray* boxed_of(const ValueSet* s) {
    SplArray* a = rt_array_new(s->n);
    for (int i = 0; i < s->n; i++) CHECK(rt_array_push(a, rt_value_float(s->v[i])), "boxed push %d", i);
    return a;
}

#if !defined(RT_F64_SELFCHECK_BOXED_ONLY)
static SplArray* packed_of(const ValueSet* s) {
    SplArray* a = rt_array_new_with_cap_f64(s->n);
    for (int i = 0; i < s->n; i++) CHECK(rt_typed_f64_push(a, s->v[i]), "packed push %d", i);
    return a;
}
#endif

/* Element i as a float's bits through the generic RuntimeValue reader. */
static int64_t generic_bits_at(SplArray* a, int64_t i, uint64_t* out) {
    int64_t v = rt_index_get(V(a), rt_value_int(i));
    if (!rt_core_is_float(v)) return 0;
    *out = to_bits(rt_core_as_float(v));
    return 1;
}

/* Canonical rendering: arrays recurse, floats print their bit pattern. */
static void canon(int64_t v, char* out, size_t cap, int depth) {
    size_t used = strlen(out);
    if (used + 64 >= cap) return;
    RtCoreArray* array = depth < 4 ? rt_core_as_registered_array(v) : NULL;
    if (array) {
        int64_t n = rt_array_len(A(v));
        snprintf(out + used, cap - used, "[%lld:", (long long)n);
        for (int64_t i = 0; i < n; i++) {
            canon(rt_index_get(v, rt_value_int(i)), out, cap, depth + 1);
            used = strlen(out);
            if (used + 2 < cap) { out[used] = ','; out[used + 1] = 0; }
        }
        used = strlen(out);
        if (used + 2 < cap) { out[used] = ']'; out[used + 1] = 0; }
        return;
    }
    if (rt_core_is_float(v)) {
        snprintf(out + used, cap - used, "f%016llx", (unsigned long long)to_bits(rt_core_as_float(v)));
        return;
    }
    if (rt_core_as_string(v)) {
        RtCoreString* s = rt_core_as_string(v);
        snprintf(out + used, cap - used, "\"%.*s\"", (int)s->len, (const char*)s->data);
        return;
    }
    snprintf(out + used, cap - used, "w%lld", (long long)v);
}

/* ---- the generic ops ---------------------------------------------------- */

typedef int64_t (*ArrayOp)(SplArray* a, const ValueSet* s);
static int64_t raw(int64_t n) { return rt_value_int(n); } /* scalar results are rendered as tagged ints */

static int64_t op_len(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_len(V(a))); }
static int64_t op_array_len(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_len(a)); }
static int64_t op_to_string(SplArray* a, const ValueSet* s) { (void)s; return rt_to_string(V(a)); }
static int64_t op_is_present(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_is_present(V(a))); }
static int64_t op_eq_boxed_twin(SplArray* a, const ValueSet* s) { return raw(rt_native_eq(V(a), V(boxed_of(s)))); }
static int64_t op_eq_twin_boxed(SplArray* a, const ValueSet* s) { return raw(rt_native_eq(V(boxed_of(s)), V(a))); }
static int64_t op_eq_self_copy(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_native_eq(V(a), V(rt_array_copy(a)))); }
static int64_t op_eq_shorter(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_native_eq(V(a), rt_slice(V(a), 1, rt_array_len(a), 1))); }
static int64_t op_eq_other(SplArray* a, const ValueSet* s) {
    SplArray* other = boxed_of(s);
    if (s->n > 0) rt_array_set(other, 0, rt_value_float(-77.0));
    return raw(rt_native_eq(V(a), V(other)));
}
static int64_t op_eq_int_array(SplArray* a, const ValueSet* s) {
    SplArray* ints = rt_array_new(s->n);
    for (int i = 0; i < s->n; i++) rt_array_push(ints, rt_value_int((int64_t)i + 1));
    return raw(rt_native_eq(V(a), V(ints)));
}
static int64_t op_slice_fwd(SplArray* a, const ValueSet* s) { (void)s; return rt_slice(V(a), 1, 4, 1); }
static int64_t op_slice_step(SplArray* a, const ValueSet* s) { (void)s; return rt_slice(V(a), 0, rt_array_len(a), 2); }
static int64_t op_slice_back(SplArray* a, const ValueSet* s) { (void)s; return rt_slice(V(a), -1, 0, -1); }
static int64_t op_string_join(SplArray* a, const ValueSet* s) { (void)s; return rt_string_join(V(a), text(", ")); }
static int64_t op_contains_first(SplArray* a, const ValueSet* s) { return raw(rt_contains(V(a), rt_value_float(s->n ? s->v[0] : 9.0))); }
static int64_t op_contains_nan(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_contains(V(a), rt_value_float(from_bits(NAN_PAYLOAD)))); }
static int64_t op_contains_zero(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_contains(V(a), rt_value_float(0.0))); }
static int64_t op_contains_int(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_contains(V(a), rt_value_int(3))); }
static int64_t op_contains_text(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_contains(V(a), text("1.5"))); }
static int64_t op_contains_missing(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_contains(V(a), rt_value_float(12345.5))); }
static int64_t op_index_of_last(SplArray* a, const ValueSet* s) { return raw(rt_array_index_of(a, rt_value_float(s->n ? s->v[s->n - 1] : 9.0))); }
static int64_t op_index_of_negzero(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_index_of(a, rt_value_float(from_bits(NEG_ZERO)))); }
static int64_t op_index_of_int(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_index_of(a, rt_value_int(3))); }
static int64_t op_index_of_missing(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_index_of(a, rt_value_float(12345.5))); }
static int64_t op_find_value(SplArray* a, const ValueSet* s) { return rt_find(V(a), rt_value_float(s->n ? s->v[s->n - 1] : 9.0)); }
static int64_t op_reverse(SplArray* a, const ValueSet* s) { (void)s; return rt_reverse(V(a)); }
static int64_t op_reverse_mut(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_reverse_mut(V(a)) == V(a)); }
static int64_t op_sort(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_sort(V(a)) == V(a)); }
static int64_t op_sorted(SplArray* a, const ValueSet* s) { (void)s; return rt_array_sorted(V(a)); }
static int64_t op_max(SplArray* a, const ValueSet* s) { (void)s; return rt_array_max(V(a)); }
static int64_t op_min(SplArray* a, const ValueSet* s) { (void)s; return rt_array_min(V(a)); }
static int64_t op_take(SplArray* a, const ValueSet* s) { (void)s; return rt_take(V(a), 3); }
static int64_t op_drop(SplArray* a, const ValueSet* s) { (void)s; return rt_drop(V(a), 2); }
static int64_t op_array_take(SplArray* a, const ValueSet* s) { (void)s; return rt_array_take(V(a), 3); }
static int64_t op_array_get_all(SplArray* a, const ValueSet* s) {
    SplArray* out = rt_array_new(0);
    for (int i = -s->n - 1; i <= s->n; i++) rt_array_push(out, rt_array_get(a, i));
    return V(out);
}
static int64_t op_index_get_all(SplArray* a, const ValueSet* s) {
    SplArray* out = rt_array_new(0);
    for (int i = -s->n - 1; i <= s->n; i++) rt_array_push(out, rt_index_get(V(a), rt_value_int(i)));
    return V(out);
}
static int64_t op_index_get_bad_index(SplArray* a, const ValueSet* s) { (void)s; return rt_index_get(V(a), text("0")); }
static int64_t op_get_all(SplArray* a, const ValueSet* s) {
    SplArray* out = rt_array_new(0);
    for (int i = -1; i <= s->n; i++) rt_array_push(out, rt_unwrap_or_self(rt_get(V(a), rt_value_int(i))));
    return V(out);
}
static int64_t op_array_at_all(SplArray* a, const ValueSet* s) {
    SplArray* out = rt_array_new(0);
    for (int i = -1; i <= s->n; i++) rt_array_push(out, rt_unwrap_or_self(rt_array_at(a, i)));
    return V(out);
}
static int64_t op_at_all(SplArray* a, const ValueSet* s) {
    SplArray* out = rt_array_new(0);
    for (int i = -1; i <= s->n; i++) rt_array_push(out, rt_unwrap_or_self(rt_at(V(a), rt_value_int(i))));
    return V(out);
}
static int64_t op_array_set(SplArray* a, const ValueSet* s) {
    int64_t r = rt_array_set(a, 0, rt_value_float(from_bits(NAN_PAYLOAD)));
    r = r * 10 + rt_array_set(a, -1, rt_value_float(from_bits(NEG_ZERO)));
    r = r * 10 + rt_array_set(a, s->n, rt_value_float(1.0));
    return raw(r);
}
static int64_t op_array_set_text(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_set_text(a, 0, rt_value_float(6.5))); }
static int64_t op_index_set(SplArray* a, const ValueSet* s) {
    int64_t r = rt_index_set(V(a), rt_value_int(0), rt_value_float(-INFINITY));
    r = r * 10 + rt_index_set(V(a), rt_value_int(-1), rt_value_float(from_bits(SUBNORMAL)));
    r = r * 10 + rt_index_set(V(a), rt_value_int(s->n), rt_value_float(1.0));
    r = r * 10 + rt_index_set(V(a), text("0"), rt_value_float(1.0));
    return raw(r);
}
static int64_t op_array_push(SplArray* a, const ValueSet* s) {
    (void)s;
    int64_t r = 0;
    for (int i = 0; i < 9; i++) r += rt_array_push(a, rt_value_float(from_bits(NAN_PAYLOAD + (uint64_t)i)));
    return raw(r);
}
static int64_t op_push(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_push(V(a), rt_value_float(from_bits(NEG_ZERO))) == V(a)); }
static int64_t op_array_clear(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_clear(a)); }
static int64_t op_clear(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_clear(V(a)) == V(a)); }
static int64_t op_reserve_then_push(SplArray* a, const ValueSet* s) {
    (void)s;
    int64_t r = rt_array_reserve(a, 100);
    return raw(r * 10 + rt_array_push(a, rt_value_float(2.75)));
}
static int64_t op_array_pop(SplArray* a, const ValueSet* s) { (void)s; return rt_array_pop(a); }
static int64_t op_pop(SplArray* a, const ValueSet* s) { (void)s; return rt_pop(V(a)); }
static int64_t op_remove(SplArray* a, const ValueSet* s) { (void)s; return rt_array_remove(V(a), 1); }
static int64_t op_remove_oob(SplArray* a, const ValueSet* s) { return rt_array_remove(V(a), s->n); }
static int64_t op_collection_remove(SplArray* a, const ValueSet* s) { (void)s; return rt_collection_remove(V(a), rt_value_int(0)); }
static int64_t op_insert(SplArray* a, const ValueSet* s) {
    int64_t r = rt_array_insert(V(a), 1, rt_value_float(9.5));
    r = r * 10 + rt_array_insert(V(a), 0, rt_value_float(from_bits(NAN_PAYLOAD)));
    r = r * 10 + rt_array_insert(V(a), rt_array_len(a), rt_value_float(-8.5));
    r = r * 10 + rt_array_insert(V(a), s->n + 100, rt_value_float(1.0));
    return raw(r);
}
static int64_t op_concat_self(SplArray* a, const ValueSet* s) { (void)s; return V(rt_array_concat(a, a)); }
static int64_t op_concat_boxed_right(SplArray* a, const ValueSet* s) { return V(rt_array_concat(a, boxed_of(s))); }
static int64_t op_concat_boxed_left(SplArray* a, const ValueSet* s) { return V(rt_array_concat(boxed_of(s), a)); }
static int64_t op_concat_text_right(SplArray* a, const ValueSet* s) {
    (void)s;
    SplArray* texts = rt_array_new(1);
    rt_array_push(texts, text("x"));
    return V(rt_array_concat(a, texts));
}
static int64_t op_copy(SplArray* a, const ValueSet* s) { (void)s; return V(rt_array_copy(a)); }
static int64_t op_copy_is_independent(SplArray* a, const ValueSet* s) {
    SplArray* copy = rt_array_copy(a);
    if (s->n > 0) rt_array_set(copy, 0, rt_value_float(-123.0));
    rt_array_push(copy, rt_value_float(5.0));
    return V(copy);
}
static int64_t op_enumerate(SplArray* a, const ValueSet* s) { (void)s; return rt_array_enumerate(V(a)); }
static int64_t op_sum(SplArray* a, const ValueSet* s) { (void)s; return rt_array_sum(V(a)); }
static int64_t op_numeric_sum(SplArray* a, const ValueSet* s) { (void)s; return rt_numeric_sum_f64(V(a)); }
static int64_t op_numeric_dot_self(SplArray* a, const ValueSet* s) { (void)s; return rt_numeric_dot_f64(V(a), V(a)); }
static int64_t op_numeric_dot_boxed(SplArray* a, const ValueSet* s) { return rt_numeric_dot_f64(V(a), V(boxed_of(s))); }
static int64_t op_all_truthy(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_all_truthy(a)); }
static int64_t op_any_truthy(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_any_truthy(a)); }
static int64_t op_extend_from(SplArray* a, const ValueSet* s) { /* a is the source */
    SplArray* dst = rt_array_new(2);
    rt_array_push(dst, rt_value_float(7.0));
    int64_t r = rt_array_extend_i64(V(dst), V(a), s->n);
    rt_array_push(dst, raw(r));
    return V(dst);
}
static int64_t op_extend_into(SplArray* a, const ValueSet* s) { /* a is the destination */
    return raw(rt_array_extend_i64(V(a), V(boxed_of(s)), s->n));
}
static int64_t op_extend_self(SplArray* a, const ValueSet* s) { return raw(rt_array_extend_i64(V(a), V(a), s->n)); }
static int64_t op_dict_key(SplArray* a, const ValueSet* s) {
    int64_t d = rt_dict_new(4);
    int64_t r = rt_dict_set(d, V(a), rt_value_int(41));
    /* looked up through an equal boxed key and through the handle itself */
    SplArray* out = rt_array_new(3);
    rt_array_push(out, raw(r));
    rt_array_push(out, rt_dict_get(d, V(boxed_of(s))));
    rt_array_push(out, rt_dict_get(d, V(a)));
    return V(out);
}
static int64_t op_dict_value(SplArray* a, const ValueSet* s) {
    (void)s;
    int64_t d = rt_dict_new(4);
    rt_dict_set(d, text("k"), V(a));
    return rt_to_string(d);
}
static int64_t op_nested_to_string(SplArray* a, const ValueSet* s) {
    (void)s;
    SplArray* outer = rt_array_new(2);
    rt_array_push(outer, V(a));
    rt_array_push(outer, V(a));
    return rt_to_string(V(outer));
}
static int64_t op_nested_eq(SplArray* a, const ValueSet* s) {
    SplArray* left = rt_array_new(1);
    SplArray* right = rt_array_new(1);
    rt_array_push(left, V(a));
    rt_array_push(right, V(boxed_of(s)));
    return raw(rt_native_eq(V(left), V(right)));
}
static int64_t op_tuple_member(SplArray* a, const ValueSet* s) {
    (void)s;
    int64_t t = rt_tuple_new(2);
    rt_tuple_set(t, 0, V(a));
    rt_tuple_set(t, 1, rt_value_int(1));
    return rt_to_string(t);
}
static int64_t elem_is_big(int64_t closure, int64_t item) { (void)closure; return rt_value_bool(rt_core_is_float(item) && rt_core_as_float(item) > 1.0); }
static int64_t elem_double(int64_t closure, int64_t item) { (void)closure; return rt_value_float(rt_core_as_float(item) * 2.0); }
static int64_t closure_of(RtArrayElemFn fn) { return rt_closure_new((int64_t)(uintptr_t)fn, 0); }
static int64_t op_filter(SplArray* a, const ValueSet* s) { (void)s; return rt_array_filter(a, closure_of(elem_is_big)); }
static int64_t op_find_closure(SplArray* a, const ValueSet* s) { (void)s; return rt_unwrap_or_self(rt_array_find(a, closure_of(elem_is_big))); }
static int64_t op_all(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_all(a, closure_of(elem_is_big))); }
static int64_t op_any(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_any(a, closure_of(elem_is_big))); }
static int64_t op_map(SplArray* a, const ValueSet* s) { (void)s; return rt_map(V(a), closure_of(elem_double)); }
static int64_t op_array_map(SplArray* a, const ValueSet* s) { (void)s; return rt_array_map(a, closure_of(elem_double)); }
static int64_t op_byte_packed(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_array_is_byte_packed(a)); }
static int64_t op_string_bytes(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_string_bytes(V(a)) == rt_core_nil()); }
static int64_t op_bytes_to_text(SplArray* a, const ValueSet* s) { (void)s; return rt_bytes_to_text(V(a)); }
static int64_t op_tuple_len(SplArray* a, const ValueSet* s) { (void)s; return raw(rt_tuple_len(V(a))); }
static int64_t op_free(SplArray* a, const ValueSet* s) { (void)s; rt_array_free(a); return raw(rt_core_as_registered_array(V(a)) == NULL); }

#define OP(fn) { #fn, fn }
static const struct { const char* name; ArrayOp fn; } ops[] = {
    OP(op_len), OP(op_array_len), OP(op_to_string), OP(op_is_present),
    OP(op_eq_boxed_twin), OP(op_eq_twin_boxed), OP(op_eq_self_copy), OP(op_eq_shorter), OP(op_eq_other), OP(op_eq_int_array),
    OP(op_slice_fwd), OP(op_slice_step), OP(op_slice_back), OP(op_string_join),
    OP(op_contains_first), OP(op_contains_nan), OP(op_contains_zero), OP(op_contains_int), OP(op_contains_text), OP(op_contains_missing),
    OP(op_index_of_last), OP(op_index_of_negzero), OP(op_index_of_int), OP(op_index_of_missing), OP(op_find_value),
    OP(op_reverse), OP(op_reverse_mut), OP(op_sort), OP(op_sorted), OP(op_max), OP(op_min),
    OP(op_take), OP(op_drop), OP(op_array_take),
    OP(op_array_get_all), OP(op_index_get_all), OP(op_index_get_bad_index), OP(op_get_all), OP(op_array_at_all), OP(op_at_all),
    OP(op_array_set), OP(op_array_set_text), OP(op_index_set), OP(op_array_push), OP(op_push),
    OP(op_array_clear), OP(op_clear), OP(op_reserve_then_push),
    OP(op_array_pop), OP(op_pop), OP(op_remove), OP(op_remove_oob), OP(op_collection_remove), OP(op_insert),
    OP(op_concat_self), OP(op_concat_boxed_right), OP(op_concat_boxed_left), OP(op_concat_text_right),
    OP(op_copy), OP(op_copy_is_independent),
   
    OP(op_enumerate), OP(op_sum), OP(op_numeric_sum), OP(op_numeric_dot_self), OP(op_numeric_dot_boxed),
    OP(op_all_truthy), OP(op_any_truthy), OP(op_extend_from), OP(op_extend_into), OP(op_extend_self),
    OP(op_dict_key), OP(op_dict_value), OP(op_nested_to_string), OP(op_nested_eq), OP(op_tuple_member),
    OP(op_filter), OP(op_find_closure), OP(op_all), OP(op_any), OP(op_map), OP(op_array_map),
    OP(op_byte_packed), OP(op_string_bytes), OP(op_bytes_to_text), OP(op_tuple_len),
    OP(op_free),
};
enum { OP_COUNT = sizeof(ops) / sizeof(ops[0]) };

static void run_op(const ValueSet* s, int op, SplArray* a, char* out, size_t cap) {
    out[0] = 0;
    canon(ops[op].fn(a, s), out, cap, 0);
    size_t used = strlen(out);
    snprintf(out + used, cap - used, " => ");
    if (ops[op].fn != op_free) canon(V(a), out, cap, 0);
}

/* The boxed results that define the contract, pinned so that a change to the
 * boxed lane is noticed here and not only as a packed-vs-boxed difference. */
static void check_boxed_characterisation(void) {
    static char got[8192];
    const ValueSet* sp = &sets[0];
    const ValueSet* ord = &sets[1];
#define BOXED(set, op, want) do { run_op(set, op_index(#op), boxed_of(set), got, sizeof got); \
    CHECK(strncmp(got, want, strlen(want)) == 0, "boxed %s over %s: got %.200s", #op, (set)->name, got); } while (0)
    int op_index(const char* name);
    BOXED(sp, op_contains_nan, "w0 ");            /* NaN is never contained */
    BOXED(sp, op_contains_zero, "w8 ");           /* 0.0 matches -0.0 / 0.0 */
    BOXED(sp, op_index_of_negzero, "w8 ");        /* -0.0 == 0.0: first hit is index 1 */
    BOXED(sp, op_eq_boxed_twin, "w0 ");           /* an array holding NaN is not equal to its twin */
    BOXED(ord, op_eq_boxed_twin, "w8 ");
    BOXED(ord, op_contains_int, "w0 ");
    BOXED(&sets[4], op_contains_int, "w0 ");      /* the integer 3 is not the float 3.0 */
    BOXED(ord, op_max, "f7e37e43c8800759c");
    BOXED(ord, op_min, "fc004000000000000");
    BOXED(ord, op_sorted, "[7:fc004000000000000,f81a56e1fc2f8f359,f3fe0000000000000,f400a000000000000,f400a000000000000,f4010000000000000,f7e37e43c8800759c,]");
    BOXED(ord, op_to_string, "\"[4.0, -2.5, 1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794");
    BOXED(sp, op_to_string, "\"[1.5, -0.0, 0.0, NaN, inf, -inf, 0.0000000000");
#undef BOXED
}

int op_index(const char* name) {
    for (int i = 0; i < OP_COUNT; i++) if (strcmp(ops[i].name, name) == 0) return i;
    fprintf(stderr, "no op %s\n", name);
    exit(2);
}

#if !defined(RT_F64_SELFCHECK_BOXED_ONLY)

static int is_packed(SplArray* a) {
    RtCoreArray* array = rt_core_as_registered_array(V(a));
    return array && (array->flags & RT_CORE_ARRAY_FLAG_F64_PACKED) != 0;
}

static void check_typed_accessors(void) {
    const ValueSet* s = &sets[0];
    SplArray* p = packed_of(s);
    CHECK(is_packed(p), "rt_array_new_with_cap_f64 must return a packed array");
    CHECK(rt_array_len(p) == s->n, "len %lld", (long long)rt_array_len(p));
    for (int i = 0; i < s->n; i++) {
        CHECK(to_bits(rt_typed_f64_at(p, i)) == to_bits(s->v[i]), "typed read %d", i);
        CHECK(to_bits(rt_typed_f64_at(p, i - s->n)) == to_bits(s->v[i]), "typed negative read %d", i);
        uint64_t bits = 0;
        CHECK(generic_bits_at(p, i, &bits) && bits == to_bits(s->v[i]), "generic read %d", i);
        int64_t boxed = rt_array_get(p, i);
        CHECK(rt_core_is_float(boxed) && to_bits(rt_value_as_float(boxed)) == to_bits(s->v[i]), "rt_array_get boxes %d", i);
    }
    CHECK(to_bits(rt_typed_f64_at(p, s->n)) == 0, "out-of-bounds typed read is 0.0");
    CHECK(to_bits(rt_typed_f64_at(p, -s->n - 1)) == 0, "out-of-bounds negative typed read is 0.0");
    CHECK(to_bits(rt_typed_f64_at(NULL, 0)) == 0 && to_bits(rt_typed_f64_at(A(9), 0)) == 0, "typed read of a non-array is 0.0");
    CHECK(rt_typed_f64_set(p, 0, from_bits(NAN_PAYLOAD + 1)) == 1, "typed set");
    CHECK(rt_typed_f64_set(p, -1, from_bits(NEG_ZERO)) == 1, "typed negative set");
    CHECK(rt_typed_f64_set(p, s->n, 1.0) == 0 && rt_typed_f64_set(p, -s->n - 1, 1.0) == 0, "out-of-bounds typed set is refused");
    CHECK(rt_typed_f64_set(NULL, 0, 1.0) == 0 && rt_typed_f64_set(A(17), 0, 1.0) == 0, "typed set of a non-array is refused");
    CHECK(rt_typed_f64_push(NULL, 1.0) == 0 && rt_typed_f64_push(A(-7), 1.0) == 0, "typed push to a non-array is refused");
    CHECK(to_bits(rt_typed_f64_at(p, 0)) == NAN_PAYLOAD + 1 && to_bits(rt_typed_f64_at(p, s->n - 1)) == NEG_ZERO, "typed set is visible");
    CHECK(rt_array_len(p) == s->n, "a refused set must not change len");
    for (int i = 0; i < 1000; i++) CHECK(rt_typed_f64_push(p, (double)i + 0.5), "grow push %d", i);
    CHECK(rt_array_len(p) == s->n + 1000 && rt_typed_f64_at(p, -1) == 999.5 && is_packed(p), "push grows and stays packed");

    /* A boxed array reaching [f64]-typed code. */
    SplArray* b = boxed_of(s);
    CHECK(!is_packed(b), "rt_array_new stays boxed");
    for (int i = 0; i < s->n; i++) CHECK(to_bits(rt_typed_f64_at(b, i)) == to_bits(s->v[i]), "typed read of boxed %d", i);
    CHECK(rt_typed_f64_set(b, 1, from_bits(NAN_PAYLOAD)) == 1 && rt_typed_f64_push(b, from_bits(NEG_ZERO)) == 1, "typed writes into boxed");
    CHECK(rt_typed_f64_set(b, 100, 1.0) == 0, "out-of-bounds typed set into boxed is refused");
    uint64_t bits = 0;
    CHECK(generic_bits_at(b, 1, &bits) && bits == NAN_PAYLOAD, "boxed slot holds a float box");
    CHECK(generic_bits_at(b, s->n, &bits) && bits == NEG_ZERO && !is_packed(b), "boxed push holds a float box");
    CHECK(rt_core_is_float(rt_array_get(b, 1)), "typed set into a boxed array stores a tagged float");

    /* A packed [f64] reaching the [i64]/[u64] typed lane through `any`: the
     * words are reinterpreted, nothing is dereferenced. */
    SplArray* q = packed_of(&sets[3]);
    CHECK((uint64_t)rt_typed_words_i64_at(q, 0) == POINTER_SHAPED, "[i64] read of packed f64 returns the raw word");
    CHECK((uint64_t)rt_typed_words_u64_at(q, 0) == POINTER_SHAPED, "[u64] read of packed f64 returns the raw word");
}

static void check_generic_ops(void) {
    static char boxed_text[8192], packed_text[8192];
    for (int si = 0; si < 5; si++) {
        for (int op = 0; op < OP_COUNT; op++) {
            /* A boxed copy shares its float boxes with the original, and one
             * box equals itself even when it holds NaN; a packed copy holds
             * values, and NaN is unequal to NaN (pinned in check_decided_differences). */
            if (si == 0 && ops[op].fn == op_eq_self_copy) continue;
            SplArray* b = boxed_of(&sets[si]);
            SplArray* p = packed_of(&sets[si]);
            run_op(&sets[si], op, b, boxed_text, sizeof boxed_text);
            run_op(&sets[si], op, p, packed_text, sizeof packed_text);
            CHECK(strcmp(boxed_text, packed_text) == 0, "%s over %s\n  boxed : %.600s\n  packed: %.600s",
                ops[op].name, sets[si].name, boxed_text, packed_text);
            if (ops[op].fn != op_free) CHECK(is_packed(p), "%s over %s de-specialised the array", ops[op].name, sets[si].name);
        }
    }
}

/* Where the packed array deliberately does not reproduce the boxed one. */
static void check_decided_differences(void) {
    static char got[8192];
    SplArray* p = packed_of(&sets[0]);
    CHECK(rt_native_eq(V(p), V(rt_array_copy(p))) == 0, "a packed array holding NaN is unequal to its copy");
    CHECK(rt_native_eq(V(p), V(p)) == 1, "an array equals itself");
    /* rt_array_join_any renders a packed element as its number; over a
     * boxed float array it reads the float box as text
     * (doc/08_tracking/bug/array_join_any_boxed_float_reads_box_as_text_2026-12-01.md). */
    got[0] = 0;
    canon(rt_array_join_any(V(packed_of(&sets[4])), text("|")), got, sizeof got, 0);
    CHECK(strcmp(got, "\"1.0|2.0|3.0|4.0|5.0\"") == 0, "join_any over packed: %s", got);
    /* f64 -> f64 is the one span copy packed f64 takes part in. */
    SplArray* dst = packed_of(&sets[1]);
    CHECK(rt_array_write_span(dst, p, 1, 3, 3) == 3, "write_span f64 -> f64");
    CHECK(to_bits(rt_typed_f64_at(dst, 1)) == NAN_PAYLOAD && rt_typed_f64_at(dst, 3) == -INFINITY && rt_typed_f64_at(dst, 4) == -1e-300,
        "write_span copied raw doubles");
    CHECK(rt_array_write_span(dst, dst, 0, 1, 3) == 3 && to_bits(rt_typed_f64_at(dst, 0)) == NAN_PAYLOAD, "overlapping write_span");
}

static void check_aliasing(void) {
    SplArray* a = packed_of(&sets[1]);
    SplArray* b = a;                               /* val b = a */
    SplArray* untagged = A(V(a) & ~(int64_t)RT_VALUE_TAG_MASK);
    int64_t before = rt_array_get(a, 0);           /* val x: any = a[0] */
    CHECK(rt_typed_f64_set(a, 0, 2.0), "set");
    CHECK(rt_typed_f64_at(b, 0) == 2.0 && rt_typed_f64_at(untagged, 0) == 2.0, "a write is visible through every handle");
    CHECK(rt_value_as_float(before) == 4.0, "a value read before the write keeps its value");
    CHECK(rt_array_set(untagged, 1, rt_value_float(8.0)) && rt_typed_f64_at(a, 1) == 8.0, "generic write through the untagged handle");
    SplArray* copy = rt_array_copy(a);
    CHECK(rt_typed_f64_set(a, 2, -1.0) && rt_typed_f64_at(copy, 2) == 1e300, "a copy does not alias");
    CHECK(is_packed(copy), "a copy of a packed array stays packed");
}

/* op: which writer stores `value` into a packed array armed for the trap. */
static int store_traps(int writer, int64_t value) {
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); exit(2); }
    if (pid == 0) {
        const ValueSet* s = &sets[0];
        SplArray* a = packed_of(s);
        SplArray* src = rt_array_new(2);
        rt_array_push(src, rt_value_float(1.0));
        rt_array_push(src, value);
        arm_trap(a, s->v, s->n);
        switch (writer) {
            case 0: rt_array_set(a, 0, value); break;
            case 1: rt_index_set(V(a), rt_value_int(1), value); break;
            case 2: rt_array_push(a, value); break;
            case 3: rt_push(V(a), value); break;
            case 4: rt_array_insert(V(a), 1, value); break;
            case 5: rt_tuple_set(V(a), 0, value); break;
            case 6: rt_array_extend_i64(V(a), V(src), -1); break;
            case 7: rt_array_extend_i64(V(a), V(src), 2); break;
            case 8: rt_array_set_text(a, 0, value); break;
            case 9: rt_array_set(a, -1, value); break;
        }
        _exit(0); /* reached only if the trap did not fire */
    }
    int status = 0;
    waitpid(pid, &status, 0);
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}
enum { WRITER_COUNT = 10 };

static void check_traps(void) {
    int64_t wide = rt_value_int(INT64_MAX);        /* a boxed wide integer */
    struct { const char* name; int64_t value; } bad[] = {
        { "text", text("1.5") }, { "integer", rt_value_int(3) }, { "integer zero", rt_value_int(0) },
        { "wide integer", wide }, { "nil", rt_core_nil() }, { "true", rt_value_bool(1) }, { "false", rt_value_bool(0) },
        { "array", V(rt_array_new(0)) },
    };
    for (int w = 0; w < WRITER_COUNT; w++) {
        for (size_t b = 0; b < sizeof bad / sizeof bad[0]; b++) {
            int status = store_traps(w, bad[b].value);
            CHECK(status == 42, "writer %d storing %s: status %d (42 = trapped with the array unchanged, 43 = trapped after a change, 0 = no trap)",
                w, bad[b].name, status);
        }
        CHECK(store_traps(w, rt_value_float(2.5)) == 0, "writer %d storing a float must not trap", w);
    }
    /* A typed word write into a packed f64 array is a type error as well. */
    fflush(NULL);
    for (int w = 0; w < 13; w++) {
        pid_t pid = fork();
        if (pid == 0) {
            SplArray* a = packed_of(&sets[1]);
            arm_trap(a, sets[1].v, sets[1].n);
            if (w == 0) rt_typed_words_i64_set(a, 0, 5);
            if (w == 1) rt_typed_words_u64_push(a, 5);
            if (w == 2) rt_typed_words_u32_set(a, 0, 5);
            if (w == 3) rt_typed_words_i64_push(a, 5);
            if (w == 4) rt_typed_words_u32_push(a, 5);
            if (w == 5) rt_typed_words_u64_set(a, 0, 5);
            if (w == 6) rt_typed_words_u64_store_known_data_at(V(a), rt_array_data_ptr(a), 0, 5);
            /* integer span / byte kernels: the word they carry is never a float */
            if (w == 7) rt_array_fill_span(a, 0, 2, 5);
            if (w == 8) rt_array_write_span(a, boxed_of(&sets[1]), 0, 0, 2);
            if (w == 9) rt_array_write_span(boxed_of(&sets[1]), a, 0, 0, 2);
            if (w == 10) rt_typed_bytes_u8_push(a, 5);
            if (w == 11) rt_bytes_u8_set(a, 0, 5);
            if (w == 12) rt_typed_bytes_u32_le_set(a, 0, 5);
            _exit(0);
        }
        int status = 0;
        waitpid(pid, &status, 0);
        CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 42, "typed word writer %d into packed f64 must trap", w);
    }
}

/* Packed f64 meeting a [u64] array (reachable only through any/unsafe).
 * concat: the boxed array of both sides' values, in either order, as in the
 * Rust runtime. extend into a [u64] destination: a type error that leaves the
 * destination unchanged (no float is converted into an integer word). */
static SplArray* words_of(const int64_t* v, int n) {
    SplArray* a = rt_array_new_with_cap_u64(n);
    for (int i = 0; i < n; i++) CHECK(rt_typed_words_u64_push(a, v[i]), "word push %d", i);
    return a;
}
static SplArray* words_watch = NULL;
static void words_exit_hook(void) {
    if (!words_watch) return;
    int ok = rt_array_len(words_watch) == 2 && rt_typed_words_u64_at(words_watch, 0) == 7 &&
        rt_typed_words_u64_at(words_watch, 1) == 9;
    _exit(ok ? 42 : 43);
}
static void check_mixed_word_kinds(void) {
    const int64_t big = ((int64_t)1 << 62) + 3;
    const int64_t wv[2] = { 7, big };
    const double fv[2] = { 1.5, from_bits(NEG_ZERO) };
    for (int order = 0; order < 2; order++) {
        SplArray* p = rt_array_new_with_cap_f64(2);
        for (int i = 0; i < 2; i++) rt_typed_f64_push(p, fv[i]);
        SplArray* w = words_of(wv, 2);
        SplArray* r = order == 0 ? rt_array_concat(p, w) : rt_array_concat(w, p);
        CHECK(r != NULL, "concat packed f64 with [u64] (order %d) must not refuse", order);
        if (!r) continue;
        RtCoreArray* ra = rt_core_array_ptr(r);
        int f0 = order == 0 ? 0 : 2, w0 = order == 0 ? 2 : 0;
        CHECK(rt_array_len(r) == 4, "concat len (order %d)", order);
        CHECK(!(ra->flags & (RT_CORE_ARRAY_FLAG_U64_PACKED | RT_CORE_ARRAY_FLAG_F64_PACKED)), "concat result is boxed (order %d)", order);
        uint64_t bits = 0;
        CHECK(generic_bits_at(r, f0, &bits) && bits == to_bits(1.5), "concat float 0 (order %d)", order);
        CHECK(generic_bits_at(r, f0 + 1, &bits) && bits == NEG_ZERO, "concat float 1 (order %d)", order);
        CHECK(rt_value_as_u64(rt_array_get(r, w0)) == 7, "concat word 0 (order %d)", order);
        CHECK(rt_value_as_u64(rt_array_get(r, w0 + 1)) == big, "concat wide word 1 (order %d)", order);
    }
    /* Packed [u64] + tagged (generic) array in both orders preserves >= 2^63 unsigned. */
    const int64_t high_u64 = (int64_t)UINT64_C(9223372036854775808);
    const int64_t max_u64 = (int64_t)UINT64_MAX;
    const int64_t u64_vals[3] = { 7, high_u64, max_u64 };
    for (int order = 0; order < 2; order++) {
        SplArray* boxed = rt_array_new(2);
        rt_array_push(boxed, rt_value_int(5));
        rt_array_push(boxed, rt_string_new((const uint8_t*)"ok", 2));
        SplArray* packed_u = words_of(u64_vals, 3);
        SplArray* r = order == 0 ? rt_array_concat(boxed, packed_u) : rt_array_concat(packed_u, boxed);
        CHECK(r != NULL, "concat tagged with [u64] (order %d) must not refuse", order);
        if (!r) continue;
        RtCoreArray* ra = rt_core_array_ptr(r);
        int b0 = order == 0 ? 0 : 3, u0 = order == 0 ? 2 : 0;
        CHECK(rt_array_len(r) == 5, "concat tagged/[u64] len (order %d)", order);
        CHECK(!(ra->flags & (RT_CORE_ARRAY_FLAG_U64_PACKED | RT_CORE_ARRAY_FLAG_F64_PACKED)),
            "concat tagged/[u64] result is boxed (order %d)", order);
        CHECK(rt_value_as_int_wide(rt_array_get(r, b0)) == 5, "concat tagged int (order %d)", order);
        CHECK(rt_value_as_u64(rt_array_get(r, u0)) == 7, "concat u64 small (order %d)", order);
        CHECK(rt_value_as_u64(rt_array_get(r, u0 + 1)) == high_u64, "concat u64 2^63 (order %d)", order);
        CHECK(rt_value_as_u64(rt_array_get(r, u0 + 2)) == max_u64, "concat u64 max (order %d)", order);
        int64_t rendered_high = rt_to_string(rt_array_get(r, u0 + 1));
        CHECK(strcmp(rt_interp_cstr(rendered_high), "9223372036854775808") == 0,
            "concat u64 2^63 renders unsigned (order %d)", order);
        int64_t rendered_max = rt_to_string(rt_array_get(r, u0 + 2));
        CHECK(strcmp(rt_interp_cstr(rendered_max), "18446744073709551615") == 0,
            "concat u64 max renders unsigned (order %d)", order);
    }
    for (int count = 0; count < 2; count++) {
        fflush(NULL);
        pid_t pid = fork();
        if (pid < 0) { perror("fork"); exit(2); }
        if (pid == 0) {
            const int64_t keep[2] = { 7, 9 };
            SplArray* dst = words_of(keep, 2);
            SplArray* src = packed_of(&sets[4]);
            fclose(stderr); /* the trap's message is expected */
            atexit(words_exit_hook);
            words_watch = dst;
            rt_array_extend_i64(V(dst), V(src), count == 0 ? 1 : -1);
            _exit(0); /* reached only if the trap did not fire */
        }
        int status = 0;
        waitpid(pid, &status, 0);
        CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 42,
            "extend packed f64 into [u64] (count case %d) must trap with the destination unchanged: status %d", count, status);
    }
}

static int64_t count_fold_item(int64_t closure, int64_t acc, int64_t item) {
    (void)closure;
    return rt_value_int(rt_value_unbox_int(acc) + rt_value_is_float(item));
}

static int64_t map_same_item(int64_t closure, int64_t item) {
    (void)closure;
    return item;
}

static void check_map_input_ownership(void) {
    SplArray* packed = rt_array_new_with_cap_f64(64);
    for (int i = 0; i < 64; i++) rt_typed_f64_push(packed, (double)i);
    int64_t predicate = closure_of(elem_is_big);
    rt_closure_set_boundary_facts(predicate, (2 << 11) | 1);
    int64_t before = rt_heap_registry_count();
    SplArray* flags = (SplArray*)(uintptr_t)rt_array_map(packed, predicate);
    int64_t growth = rt_heap_registry_count() - before;
    CHECK(growth == 1, "map retained %lld heap objects; expected only the result array", (long long)growth);
    CHECK(rt_array_len(flags) == 64, "mapped predicate returned one value per item");
    CHECK(!rt_core_value_truthy(spl_core_array_value_at(flags, 0)) &&
          rt_core_value_truthy(spl_core_array_value_at(flags, 63)), "mapped predicate values");

    int64_t identity = closure_of(map_same_item);
    SplArray* values = (SplArray*)(uintptr_t)rt_array_map(packed, identity);
    CHECK(rt_core_as_float(spl_core_array_value_at(values, 63)) == 63.0, "unmarked map can return its item");

    SplArray* tagged = rt_array_new(1);
    int64_t existing = rt_value_float(3.5);
    rt_array_push(tagged, existing);
    rt_array_map(tagged, predicate);
    CHECK(spl_core_array_value_at(tagged, 0) == existing && rt_core_as_float(existing) == 3.5,
          "mapping a tagged array preserves its existing float");
}

static int64_t remember_rejected_item(int64_t closure, int64_t item) {
    rt_closure_set_capture(closure, 0, item);
    return rt_value_bool(0);
}

static void check_filter_input_ownership(void) {
    SplArray* packed = rt_array_new_with_cap_f64(64);
    for (int i = 0; i < 64; i++) rt_typed_f64_push(packed, i & 1 ? 2.0 : 0.0);
    int64_t predicate = closure_of(elem_is_big);
    rt_closure_set_boundary_facts(predicate, (2 << 11) | 1);
    int64_t before = rt_heap_registry_count();
    SplArray* kept = (SplArray*)(uintptr_t)rt_array_filter(packed, predicate);
    int64_t growth = rt_heap_registry_count() - before;
    CHECK(growth == 33, "filter retained %lld heap objects; expected the output and its 32 boxed elements", (long long)growth);
    CHECK(rt_array_len(kept) == 32 && rt_core_as_float(spl_core_array_value_at(kept, 31)) == 2.0,
          "filter preserves accepted packed elements");

    int64_t remembers = rt_closure_new((int64_t)(uintptr_t)remember_rejected_item, 1);
    kept = (SplArray*)(uintptr_t)rt_array_filter(packed, remembers);
    int64_t captured = rt_closure_get_capture(remembers, 0);
    CHECK(rt_array_len(kept) == 0 && rt_core_is_float(captured) && rt_core_as_float(captured) == 2.0,
          "unmarked rejecting predicate can retain its input");

    SplArray* tagged = rt_array_new(1);
    int64_t original = rt_value_float(0.0);
    rt_array_push(tagged, original);
    kept = (SplArray*)(uintptr_t)rt_array_filter(tagged, predicate);
    CHECK(rt_array_len(kept) == 0 && spl_core_array_value_at(tagged, 0) == original && rt_core_is_float(original),
          "rejecting a tagged input leaves its existing float owned by the source");
}

static void check_fold_ownership(void) {
    SplArray* packed = packed_of(&sets[0]);
    int64_t closure = rt_closure_new((int64_t)(uintptr_t)count_fold_item, 0);
    rt_closure_set_boundary_facts(closure, (3 << 11) | 2);
    int64_t before = rt_heap_registry_count();
    int64_t count = rt_array_reduce(packed, rt_value_int(0), closure);
    CHECK(rt_value_unbox_int(count) == rt_array_len(packed), "fold consumes each packed float");
    CHECK(rt_heap_registry_count() == before, "consumed packed fold items do not accumulate");

    int64_t init = rt_value_float(2.0);
    int64_t token = rt_float_unscoped_token(init);
    int64_t other = rt_value_float(2.0);
    CHECK(rt_float_release_fresh_unless_returned(token, init) == 0, "empty fold keeps the returned init");
    CHECK(rt_float_release_fresh_unless_returned(token, other) == 1, "equal floats in distinct boxes retain distinct ownership");
    CHECK(rt_float_release_fresh(other) == 1, "fold result remains owned");
}

static void check_accounting(void) {
    int64_t count0 = rt_heap_registry_count();
    int64_t allocs0 = atomic_load_explicit(&rt_core_heap_total_allocs, memory_order_relaxed);
    SplArray* a = rt_array_new_with_cap_f64(4);
    CHECK(rt_heap_registry_count() == count0 + 1, "one registry entry per packed array");
    for (int i = 0; i < 100000; i++) rt_typed_f64_push(a, (double)i);
    double sum = 0.0;
    for (int i = 0; i < 100000; i++) { rt_typed_f64_set(a, i, rt_typed_f64_at(a, i) + 1.0); sum += rt_typed_f64_at(a, i); }
    CHECK(sum == 5000050000.0, "sum %f", sum);
    CHECK(rt_heap_registry_count() == count0 + 1, "typed stores and reads register nothing (count moved by %lld)",
        (long long)(rt_heap_registry_count() - count0));
    CHECK(atomic_load_explicit(&rt_core_heap_total_allocs, memory_order_relaxed) - allocs0 <= 1,
        "typed stores and reads box nothing");
    CHECK(core_aux_array_data_bytes(rt_core_as_registered_array(V(a))) >= 100000 * 8, "aux bytes count 8 per element");

    /* Deep free: a packed array is a leaf, nothing is followed. */
    SplArray* shaped = packed_of(&sets[3]);
    CHECK(rt_array_free_deep(V(shaped)) == 1 && !rt_core_as_registered_array(V(shaped)), "deep free of a packed array");
    SplArray* outer = rt_array_new(2);
    SplArray* inner = packed_of(&sets[0]);
    rt_array_push(outer, V(inner));
    CHECK(rt_array_free_deep(V(outer)) == 1 && !rt_core_as_registered_array(V(inner)), "deep free through an outer array");
    CHECK(rt_array_free_deep(V(a)) == 1 && rt_heap_registry_count() == count0, "registry count returns after the frees (%lld)",
        (long long)(rt_heap_registry_count() - count0));

    /* Reference counting: releasing a packed array frees no element. */
    SplArray* rc = packed_of(&sets[3]);
    int64_t probe = rt_value_float(1.25);
    CHECK(rt_rc_share(V(rc)) == 1 && rt_rc_count(V(rc)) == 1, "rc share");
    CHECK(rt_rc_retain(V(rc)) == 1 && rt_rc_release(V(rc)) == 1 && rt_core_as_registered_array(V(rc)), "rc retain/release keeps it");
    CHECK(rt_rc_release(V(rc)) == 1 && !rt_core_as_registered_array(V(rc)), "last rc release frees it");
    CHECK(rt_core_is_float(probe) && rt_value_as_float(probe) == 1.25, "an unrelated float box survives");

    /* Transient scope: a packed array made in a scope is reclaimed with it,
     * and a promoted one survives with its elements. */
    int64_t count1 = rt_heap_registry_count();
    CHECK(rt_transient_array_scope_begin() == 1, "scope begin");
    SplArray* scratch = packed_of(&sets[0]);
    SplArray* kept = packed_of(&sets[3]);
    CHECK(rt_transient_array_scope_pause() == 1, "scope pause");
    CHECK(rt_transient_heap_promote(V(kept)) == 1, "promote a packed array");
    CHECK(rt_transient_array_scope_end() == 1, "scope end");
    CHECK(!rt_core_as_registered_array(V(scratch)), "a transient packed array is reclaimed");
    CHECK(rt_core_as_registered_array(V(kept)) && to_bits(rt_typed_f64_at(kept, 0)) == POINTER_SHAPED, "a promoted packed array survives");
    CHECK(rt_heap_registry_count() == count1 + 1, "scope reclaim leaves only the promoted array (%lld)",
        (long long)(rt_heap_registry_count() - count1));
}

static void check_data_pointer(void) {
    SplArray* a = packed_of(&sets[0]);
    const double* data = (const double*)(uintptr_t)rt_array_data_ptr(a);
    CHECK(data != NULL, "data pointer");
    for (int i = 0; data && i < sets[0].n; i++) CHECK(to_bits(data[i]) == to_bits(sets[0].v[i]), "raw double at %d", i);
    /* A packed f64 array is not a byte source. */
    CHECK(rt_array_bytes_basis_ptr(a) == 0 && rt_array_bytes_basis_len(a) <= 0, "no byte basis for packed f64");
    /* u32/byte kernels refuse it or read numbers, never follow a word. */
    (void)rt_bytes_to_text(V(a));
    (void)rt_tls_wire_from_bytes(V(a));
}

static void* thread_body(void* arg) {
    long id = (long)arg;
    SplArray* a = rt_array_new_with_cap_f64(0);
    double sum = 0.0;
    for (int i = 0; i < 20000; i++) rt_typed_f64_push(a, (double)(i + id));
    for (int i = 0; i < 20000; i++) { rt_typed_f64_set(a, i, rt_typed_f64_at(a, i) * 2.0); sum += rt_typed_f64_at(a, i); }
    int64_t boxed = rt_array_get(a, 19999);
    int ok = sum == 2.0 * (19999.0 * 20000.0 / 2.0 + 20000.0 * (double)id) && rt_value_as_float(boxed) == 2.0 * (19999.0 + (double)id);
    rt_array_free(a);
    return (void*)(intptr_t)ok;
}

static void check_threads(void) {
    pthread_t t[4];
    for (long i = 0; i < 4; i++) pthread_create(&t[i], NULL, thread_body, (void*)i);
    for (int i = 0; i < 4; i++) {
        void* ok = NULL;
        pthread_join(t[i], &ok);
        CHECK(ok != NULL, "thread %d", i);
    }
}
#endif /* !RT_F64_SELFCHECK_BOXED_ONLY */

int main(void) {
    init_sets();
    check_boxed_characterisation();
#if !defined(RT_F64_SELFCHECK_BOXED_ONLY)
    check_typed_accessors();
    check_generic_ops();
    check_decided_differences();
    check_aliasing();
    check_traps();
    check_mixed_word_kinds();
    check_accounting();
    check_fold_ownership();
    check_map_input_ownership();
    check_filter_input_ownership();
    check_data_pointer();
    check_threads();
#endif
    if (failures) {
        fprintf(stderr, "rt_f64_array_semantics_selfcheck: %d failure(s)\n", failures);
        return 1;
    }
    printf("rt_f64_array_semantics_selfcheck: PASS (%d generic ops x 5 value sets)\n", (int)OP_COUNT);
    return 0;
}
#endif
