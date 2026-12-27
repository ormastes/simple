/* Selfcheck: how does the C dict key raw class vs value-struct blocks?
 *
 * Class instances stay raw `rt_alloc` (or `RT_BASIC_CLASS_HEADER | nominal_id`)
 * blocks -> IDENTITY-keyed so distinct field-equal class objects never merge.
 * Value structs (both initial allocations and aggregate copies) register
 * `RT_BASIC_STRUCT_HEADER` (`RT_BASIC_KIND_STRUCT`, todo #1221) via
 * `rt_struct_alloc_typed` -> VALUE-keyed word by word while keeping scalar/class
 * fast paths untouched.
 *
 * ASSERTED (H*): CRuby RBasic.flags-style 4-kind O(1) bitmask discrimination
 *   (`CLASS`, `STRUCT`, `BOXED_UNIT`, `BOXED_U64`).
 * ASSERTED (C*): identity semantics, the class contract.
 *   C1 two field-equal class objects stay two entries (both untyped and typed).
 *   C2 each object finds its own entry.
 *   C3 a mutated class key stays reachable (identity hash survives mutation).
 * ASSERTED (G*): structural value semantics for marked structs
 *   (dict_struct_key_identity_keyed_copied_key_misses_2026-09-13).
 *   G1 lookup via unnamed or named struct copy hits the original entry.
 *   G2 inserting via struct copy updates in place (`len == 1`).
 *   G3 independent heap-string copies and raw scalar `(w & 7) == 2` fields hit.
 *   G4 struct carrying a class field preserves pointer identity on that field.
 * P0 is the live control (int keys).
 *
 * Build + run (clang, never gcc; never -lsqlite3). Only runtime_native.c is
 * linked; the hosted providers it references are never called here:
 *   . scripts/setup/llvm-toolchain-env.shs
 *   $CC -std=gnu11 -O1 -w -fno-pic -no-pie -o /tmp/dict_struct_probe \
 *     src/runtime/test/rt_dict_struct_key_hash_selfcheck.c \
 *     src/runtime/runtime_native.c \
 *     -Wl,--unresolved-symbols=ignore-all -lm -lpthread -ldl
 */
#include <stdio.h>
#include <stdint.h>
#include <string.h>

#define SIMPLE_RT_BASIC_FLAGS_ONLY 1
#include "../struct_type_registry_impl.h"

extern void*   rt_alloc(int64_t size);
extern void*   rt_struct_alloc_typed(int64_t size, int64_t type_id);
extern int64_t rt_struct_type_id(int64_t value);
extern int8_t  rt_struct_check_type(int64_t value, int64_t expected_type_id);
extern int64_t rt_string_new(const uint8_t* bytes, uint64_t len);
extern int64_t rt_dict_new(int64_t cap_hint);
extern int8_t  rt_dict_set(int64_t dict, int64_t key, int64_t value);
extern int64_t rt_dict_get(int64_t dict, int64_t key);
extern int64_t rt_dict_len(int64_t dict);
extern int64_t rt_native_eq(int64_t left, int64_t right);

static int failures = 0;

static int64_t mki(int64_t v) { return v << 3; }
static int64_t txt(const char* s) { return rt_string_new((const uint8_t*)s, (uint64_t)strlen(s)); }
static int64_t tag(void* p) { return (int64_t)((uintptr_t)p | 1u); }
static int64_t* words(int64_t v) { return (int64_t*)((uintptr_t)v & ~(uintptr_t)7); }

/* Two-field class block (untyped rt_alloc, as codegen emits for class). */
static int64_t mk_class_obj(int64_t id, const char* name) {
    int64_t* w = (int64_t*)rt_alloc(16);
    w[0] = mki(id);
    w[1] = txt(name);
    return tag(w);
}

/* Typed class block (RT_BASIC_CLASS_HEADER | nominal_id). */
static int64_t mk_typed_class_obj(uint64_t nominal_id, int64_t id, const char* name) {
    int64_t* w = (int64_t*)rt_struct_alloc_typed(
        16, (int64_t)(RT_BASIC_CLASS_HEADER | (nominal_id & RT_BASIC_TYPE_ID_MASK)));
    w[0] = mki(id);
    w[1] = txt(name);
    return tag(w);
}

/* Two-field value struct block (RT_BASIC_STRUCT_HEADER | nominal_id).
 * Note field 0 stores RAW untagged i64 (just as native struct codegen does),
 * including values like 2 whose low 3 bits match RT_VALUE_TAG_FLOAT! */
static int64_t mk_struct(uint64_t nominal_id, int64_t raw_id, const char* name) {
    int64_t* w = (int64_t*)rt_struct_alloc_typed(
        16, (int64_t)(RT_BASIC_STRUCT_HEADER | (nominal_id & RT_BASIC_TYPE_ID_MASK)));
    w[0] = raw_id;
    w[1] = txt(name);
    return tag(w);
}

/* Codegen struct copy when nominal type is unknown/erased (unnamed struct copy). */
static int64_t copy_struct_unnamed(int64_t v) {
    int64_t* dst = (int64_t*)rt_struct_alloc_typed(16, (int64_t)RT_BASIC_STRUCT_HEADER);
    memcpy(dst, words(v), 16);
    return tag(dst);
}

/* Codegen struct copy when nominal type is preserved. */
static int64_t copy_struct_typed(uint64_t nominal_id, int64_t v) {
    int64_t* dst = (int64_t*)rt_struct_alloc_typed(
        16, (int64_t)(RT_BASIC_STRUCT_HEADER | (nominal_id & RT_BASIC_TYPE_ID_MASK)));
    memcpy(dst, words(v), 16);
    return tag(dst);
}

static void check(const char* label, int ok) {
    printf("%-56s %s\n", label, ok ? "PASS" : "FAIL");
    if (!ok) failures++;
}

int main(void) {
    uint64_t f_cls  = RT_BASIC_CLASS_HEADER | 0x1111ULL;
    uint64_t f_str  = RT_BASIC_STRUCT_HEADER | 0x2222ULL;
    uint64_t f_unit = RT_BASIC_BOXED_UNIT_HEADER | 0x3333ULL;
    uint64_t f_u64  = RT_BASIC_BOXED_U64_HEADER | 0x4444ULL;
    check("H1 O(1) 4-kind header flags non-overlapping",
          RT_BASIC_IS_CLASS(f_cls) && !RT_BASIC_IS_STRUCT(f_cls) &&
          RT_BASIC_IS_STRUCT(f_str) && !RT_BASIC_IS_CLASS(f_str) &&
          RT_BASIC_IS_BOXED_UNIT(f_unit) && !RT_BASIC_IS_STRUCT(f_unit) &&
          RT_BASIC_IS_BOXED_U64(f_u64) && !RT_BASIC_IS_STRUCT(f_u64) &&
          RT_BASIC_NOMINAL_ID(f_str) == 0x2222ULL);

    int64_t d0 = rt_dict_new(8);
    rt_dict_set(d0, mki(5), mki(50));
    check("P0 int key control", rt_dict_get(d0, mki(5)) == mki(50));

    int64_t d = rt_dict_new(8);
    int64_t a = mk_class_obj(1, "node");
    int64_t b = mk_class_obj(1, "node");
    rt_dict_set(d, a, mki(10));
    rt_dict_set(d, b, mki(20));
    check("C1 two field-equal class objects stay two entries", rt_dict_len(d) == 2);
    check("C2 each object finds its own entry",
          rt_dict_get(d, a) == mki(10) && rt_dict_get(d, b) == mki(20));
    words(a)[0] = mki(99);
    check("C3 mutated class key stays reachable", rt_dict_get(d, a) == mki(10));

    int64_t dc_typed = rt_dict_new(8);
    int64_t tc1 = mk_typed_class_obj(0xABCDULL, 7, "cls");
    int64_t tc2 = mk_typed_class_obj(0xABCDULL, 7, "cls");
    rt_dict_set(dc_typed, tc1, mki(71));
    rt_dict_set(dc_typed, tc2, mki(72));
    check("C4 typed CLASS header preserves identity & nominal id",
          rt_dict_len(dc_typed) == 2 &&
          rt_dict_get(dc_typed, tc1) == mki(71) &&
          rt_dict_get(dc_typed, tc2) == mki(72) &&
          rt_struct_type_id(tc1) == 0xABCD &&
          rt_struct_check_type(tc1, 0xABCD) == 1 &&
          rt_native_eq(tc1, tc2) == 0);

    int64_t ds = rt_dict_new(8);
    /* Raw scalar 2 has (w & 7) == 2 (TAG_FLOAT) -- verifies raw word safety! */
    int64_t k = mk_struct(0x4242ULL, 2, "alpha");
    check("H2 STRUCT header preserves nominal rt_struct_type_id",
          rt_struct_type_id(k) == 0x4242 && rt_struct_check_type(k, 0x4242) == 1);
    rt_dict_set(ds, k, mki(100));
    int64_t c_unnamed = copy_struct_unnamed(k);
    int64_t c_typed   = copy_struct_typed(0x4242ULL, k);
    int64_t c_fresh   = mk_struct(0x4242ULL, 2, "alpha");
    check("G1 struct copy lookup hits (unnamed, typed, fresh)",
          rt_dict_get(ds, c_unnamed) == mki(100) &&
          rt_dict_get(ds, c_typed) == mki(100) &&
          rt_dict_get(ds, c_fresh) == mki(100) &&
          rt_native_eq(k, c_unnamed) == 1 &&
          rt_native_eq(k, c_fresh) == 1);
    rt_dict_set(ds, c_unnamed, mki(200));
    rt_dict_set(ds, c_fresh, mki(300));
    check("G2 insert via struct copy collapses to len=1",
          rt_dict_len(ds) == 1 && rt_dict_get(ds, k) == mki(300));

    int64_t k_diff = mk_struct(0x4242ULL, 3, "alpha");
    check("G3 structurally distinct struct misses",
          rt_dict_get(ds, k_diff) == 3 /* RT_NIL */ && rt_native_eq(k, k_diff) == 0);

    /* Struct holding a class reference field: equal when sharing the same class
     * instance, distinct when pointing to a different field-equal class instance. */
    int64_t ds_ref = rt_dict_new(8);
    int64_t s_ref1 = mk_struct(0x5151ULL, 9, "x");
    words(s_ref1)[1] = a;
    int64_t s_ref1_copy = copy_struct_unnamed(s_ref1);
    int64_t s_ref2 = mk_struct(0x5151ULL, 9, "x");
    words(s_ref2)[0] = 9;
    words(s_ref2)[1] = b;
    rt_dict_set(ds_ref, s_ref1, mki(900));
    check("G4 struct with class field keeps class identity",
          rt_dict_get(ds_ref, s_ref1_copy) == mki(900) &&
          rt_dict_get(ds_ref, s_ref2) == 3 /* RT_NIL */);

    /* [S12]/[S13] Value struct with vtable_ptr at [ptr+0], raw odd i64=4097
     * (looks like TAG_HEAP!), and raw f64 -0.0 vs +0.0, plus layout inheritance
     * on AggregateCopy via nominal_id without packed layout on copy site. */
    uint64_t vt_layout = RT_STRUCT_LAYOUT_PRESENT_BIT |
                         RT_STRUCT_LAYOUT_HAS_VTABLE_BIT |
                         ((uint64_t)RT_SFIELD_RAW64 << 3) |
                         ((uint64_t)RT_SFIELD_F64 << 6);
    uint64_t packed_24 = spl_struct_pack_size_layout(24, vt_layout);
    uint64_t vt_tid = RT_BASIC_STRUCT_HEADER | 0x6262ULL;
    int64_t* vt1 = (int64_t*)rt_struct_alloc_typed((int64_t)packed_24, (int64_t)vt_tid);
    int64_t* vt2 = (int64_t*)rt_struct_alloc_typed((int64_t)packed_24, (int64_t)vt_tid);
    double neg_zero = -0.0, pos_zero = 0.0;
    vt1[0] = 0x11110000; /* simulated vtable_ptr slot 0 */
    vt2[0] = 0x22220000; /* distinct vtable_ptr word skipped by HAS_VTABLE */
    vt1[1] = 4097;       /* odd i64 >= 4096 (low bits == 1 == TAG_HEAP!) */
    vt2[1] = 4097;
    memcpy(&vt1[2], &neg_zero, 8);
    memcpy(&vt2[2], &pos_zero, 8);
    int64_t k_vt1 = tag(vt1);
    int64_t k_vt2 = tag(vt2);
    /* Copy passing plain byte size 24 + propagated nominal_id inherits vt_layout! */
    int64_t* vt_copy_p = (int64_t*)rt_struct_alloc_typed(
        24, (int64_t)(RT_BASIC_STRUCT_HEADER | (uint64_t)rt_struct_type_id(k_vt1)));
    memcpy(vt_copy_p, vt1, 24);
    int64_t k_vt_copy = tag(vt_copy_p);
    int64_t ds_vt = rt_dict_new(8);
    rt_dict_set(ds_vt, k_vt1, mki(777));
    check("G5 vtable skip + odd i64 + f64 -0.0/+0.0 + copy layout",
          rt_dict_get(ds_vt, k_vt2) == mki(777) &&
          rt_dict_get(ds_vt, k_vt_copy) == mki(777) &&
          rt_native_eq(k_vt1, k_vt2) == 1);

    /* Pure-Simple MirToLlvm emits untagged 8-byte-aligned struct/class pointers
     * ((ptr & 7) == 0). Untagged value structs must hash/compare structurally,
     * while untagged class allocations remain strictly pointer-identity keyed. */
    uint64_t llvm_layout = RT_STRUCT_LAYOUT_PRESENT_BIT |
                           ((uint64_t)RT_SFIELD_RAW64 << 3) |
                           ((uint64_t)RT_SFIELD_AUTO << 6);
    uint64_t llvm_packed_16 = spl_struct_pack_size_layout(16, llvm_layout);
    int64_t* us1 = (int64_t*)rt_struct_alloc_typed((int64_t)llvm_packed_16, (int64_t)(RT_BASIC_STRUCT_HEADER | 0x7373ULL));
    int64_t* us2 = (int64_t*)rt_struct_alloc_typed((int64_t)llvm_packed_16, (int64_t)(RT_BASIC_STRUCT_HEADER | 0x7373ULL));
    us1[0] = 42; us1[1] = txt("llvm-pure");
    us2[0] = 42; us2[1] = txt("llvm-pure");
    int64_t* uc1 = (int64_t*)rt_alloc(16);
    int64_t* uc2 = (int64_t*)rt_alloc(16);
    uc1[0] = 42; uc1[1] = us1[1];
    uc2[0] = 42; uc2[1] = us2[1];
    int64_t ds_untagged = rt_dict_new(8);
    rt_dict_set(ds_untagged, (int64_t)(uintptr_t)us1, mki(888));
    rt_dict_set(ds_untagged, (int64_t)(uintptr_t)uc1, mki(111));
    check("G6 untagged MirToLlvm struct hits by value while untagged class keeps identity",
          rt_dict_get(ds_untagged, (int64_t)(uintptr_t)us2) == mki(888) &&
          rt_dict_get(ds_untagged, (int64_t)(uintptr_t)uc2) == 3 /* RT_NIL */ &&
          rt_native_eq((int64_t)(uintptr_t)us1, (int64_t)(uintptr_t)us2) == 1 &&
          rt_native_eq((int64_t)(uintptr_t)uc1, (int64_t)(uintptr_t)uc2) == 0);

    printf("RESULT: %s (%d failure(s))\n", failures ? "FAIL" : "PASS", failures);
    return failures ? 1 : 0;
}
