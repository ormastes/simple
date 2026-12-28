/* Self-check for boxed numeric leaf release and alias-safe dict overwrite APIs:
 *   - rt_boxed_number_release_fresh (RtCoreFloat slab+malloc, RtCoreWideInt, RtCoreUInt)
 *   - rt_float_release_fresh rc-rooted guard
 *   - rt_dict_set_release_fresh_num (both normal and 70%-load pre-resize overwrite paths)
 *   - rt_dict_remove_release_fresh_num
 *
 * Also verifies rt_dict_set remains alias-safe when rt_dict_get or rt_dict_copy
 * holds the replaced boxed pointer.
 *
 * Build + run (from repo root):
 *   clang -std=gnu11 -O1 -D_GNU_SOURCE -DSIMPLE_CORE_C_STANDALONE=1 -DSIMPLE_RUNTIME_MEMORY_OWNER=1 \
 *     -Isrc/runtime -o /tmp/rt_boxed_num src/runtime/test/rt_boxed_number_release_selfcheck.c \
 *     src/runtime/runtime_native.c src/runtime/runtime_any_ops.c src/runtime/runtime_memory.c \
 *     src/runtime/runtime_legacy_core.c src/runtime/runtime_memtrack.c src/runtime/runtime_simd_utf8.c \
 *     src/runtime/runtime_db.c src/runtime/runtime_privdrop_v1.c \
 *     -lm -lpthread -ldl -Wl,--unresolved-symbols=ignore-all && /tmp/rt_boxed_num
 */
#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_boxed_number_release_selfcheck is POSIX-only"); return 77; }
#else
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int64_t rt_dict_new(int64_t cap_hint);
extern int8_t  rt_dict_set(int64_t dict, int64_t key, int64_t value);
extern int8_t  rt_dict_set_release_fresh_num(int64_t dict, int64_t key, int64_t value);
extern int64_t rt_dict_get(int64_t dict, int64_t key);
extern int8_t  rt_dict_remove_release_fresh_num(int64_t dict, int64_t key);
extern int64_t rt_dict_len(int64_t dict);
extern int64_t rt_dict_copy(int64_t dict);
extern int64_t rt_value_int(int64_t v);
extern int64_t rt_value_int_wide(int64_t v);
extern int64_t rt_value_as_int_wide(int64_t v);
extern int64_t rt_value_u64(int64_t bits);
extern int64_t rt_value_as_u64(int64_t v);
extern int64_t rt_value_float(double v);
extern double  rt_value_as_float(int64_t v);
extern int8_t  rt_value_is_float(int64_t v);
extern int64_t rt_value_nil(void);
extern int64_t rt_float_release_fresh(int64_t v);
extern int64_t rt_boxed_number_release_fresh(int64_t v);
extern int64_t rt_string_new(const char* s, int64_t len);
extern int64_t rt_array_new(int64_t cap);
extern int8_t  rt_rc_share(int64_t v);
extern int8_t  rt_rc_release(int64_t v);
extern int8_t  rt_transient_array_scope_begin(void);
extern int8_t  rt_transient_array_scope_end(void);
extern int64_t rt_heap_registry_count(void);

static int failures = 0;

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        failures++; \
        fprintf(stderr, "FAIL: %s\n", msg); \
    } \
} while (0)

static void check_alias_and_guards(void) {
    int64_t d = rt_dict_new(4);
    int64_t k1 = rt_value_int(1);

    /* Alias safety: rt_dict_set must not free an entry still held via get/copy. */
    int64_t f1 = rt_value_float(1.5);
    int64_t f2 = rt_value_float(2.5);
    CHECK(rt_dict_set(d, k1, f1) == 1, "dict_set f1");
    int64_t saved = rt_dict_get(d, k1);
    CHECK(saved == f1, "rt_dict_get returns aliased pointer");
    int64_t dcopy = rt_dict_copy(d);
    CHECK(rt_dict_set(d, k1, f2) == 1, "dict_set overwrite f2");
    CHECK(rt_value_as_float(saved) == 1.5, "aliased saved float unchanged");
    CHECK(rt_value_as_float(rt_dict_get(dcopy, k1)) == 1.5, "copied dict entry unchanged");
    CHECK(rt_value_as_float(rt_dict_get(d, k1)) == 2.5, "updated dict entry readable");

    /* Self-overwrite guard. */
    CHECK(rt_dict_set_release_fresh_num(d, k1, f2) == 1, "self-overwrite succeeds");
    CHECK(rt_value_is_float(f2) && rt_value_as_float(f2) == 2.5, "self-overwrite preserves box");

    /* Key-equals-value guard (set and remove). */
    int64_t kv = rt_value_float(3.25);
    int64_t f3 = rt_value_float(4.75);
    CHECK(rt_dict_set_release_fresh_num(d, kv, kv) == 1, "insert kv=kv");
    CHECK(rt_dict_set_release_fresh_num(d, kv, f3) == 1, "overwrite kv->f3");
    CHECK(rt_value_is_float(kv) && rt_value_as_float(kv) == 3.25, "key box preserved on overwrite");
    CHECK(rt_dict_set_release_fresh_num(d, kv, kv) == 1, "restore kv->kv");
    CHECK(rt_boxed_number_release_fresh(f3) == 0, "f3 already released when overwritten by kv");
    CHECK(rt_dict_remove_release_fresh_num(d, kv) == 1, "remove kv->kv");
    CHECK(rt_value_is_float(kv) && rt_value_as_float(kv) == 3.25, "key box preserved on remove");
    CHECK(rt_boxed_number_release_fresh(kv) == 1, "manual release kv");

    /* RC-rooted guard. */
    int64_t rf = rt_value_float(7.5);
    int64_t rw = rt_value_int_wide(4000000000000000123LL);
    int64_t ru = rt_value_u64((int64_t)UINT64_C(0x9000000000000042));
    CHECK(rt_rc_share(rf) == 1 && rt_rc_share(rw) == 1 && rt_rc_share(ru) == 1, "rc_share boxed nums");
    CHECK(rt_float_release_fresh(rf) == 0, "rt_float_release_fresh refuses rc-rooted float");
    CHECK(rt_boxed_number_release_fresh(rf) == 0, "boxed_release refuses rc-rooted float");
    CHECK(rt_boxed_number_release_fresh(rw) == 0, "boxed_release refuses rc-rooted wide int");
    CHECK(rt_boxed_number_release_fresh(ru) == 0, "boxed_release refuses rc-rooted uint");
    CHECK(rt_dict_set_release_fresh_num(d, rt_value_int(10), rf) == 1, "insert rc float");
    CHECK(rt_dict_set_release_fresh_num(d, rt_value_int(10), rt_value_float(8.5)) == 1, "overwrite rc float");
    CHECK(rt_value_is_float(rf) && rt_value_as_float(rf) == 7.5, "rc float still live");
    CHECK(rt_dict_remove_release_fresh_num(d, rt_value_int(10)) == 1, "remove 8.5");
    CHECK(rt_rc_release(rf) == 1 && rt_rc_release(rw) == 1 && rt_rc_release(ru) == 1, "rc_release frees");

    /* Transient-scope guard. */
    int64_t c0 = rt_heap_registry_count();
    CHECK(rt_transient_array_scope_begin() == 1, "scope begin");
    int64_t sf = rt_value_float(9.5);
    int64_t sw = rt_value_int_wide(5000000000000000000LL);
    int64_t su = rt_value_u64((int64_t)UINT64_C(0xa000000000000000));
    CHECK(rt_boxed_number_release_fresh(sf) == 0, "refuse scoped float");
    CHECK(rt_boxed_number_release_fresh(sw) == 0, "refuse scoped wide int");
    CHECK(rt_boxed_number_release_fresh(su) == 0, "refuse scoped uint");
    CHECK(rt_transient_array_scope_end() == 1, "scope end");
    CHECK(rt_heap_registry_count() == c0, "scope end reclaimed all 3");

    /* Fail-closed on immediates, non-numeric heap objects, and fake pointers. */
    CHECK(rt_boxed_number_release_fresh(rt_value_int(42)) == 0, "refuse tagged int");
    CHECK(rt_boxed_number_release_fresh(rt_value_nil()) == 0, "refuse nil");
    CHECK(rt_boxed_number_release_fresh(0x3ff0000000000002LL) == 0, "refuse inline TAG_FLOAT");
    CHECK(rt_boxed_number_release_fresh(rt_string_new("hi", 2)) == 0, "refuse string");
    CHECK(rt_boxed_number_release_fresh(rt_array_new(2)) == 0, "refuse array");
    CHECK(rt_boxed_number_release_fresh(d) == 0, "refuse dict");
    struct { uint32_t k, s; uint64_t v; } fake = { 0x464C5431U, 0, 0 };
    CHECK(rt_boxed_number_release_fresh((int64_t)((uintptr_t)&fake | 1ULL)) == 0, "refuse fake FLT1");
    fake.k = 0x494E5431U;
    CHECK(rt_boxed_number_release_fresh((int64_t)((uintptr_t)&fake | 1ULL)) == 0, "refuse fake INT1");
    fake.k = 0x55494E54U;
    CHECK(rt_boxed_number_release_fresh((int64_t)((uintptr_t)&fake | 1ULL)) == 0, "refuse fake UINT");
    CHECK(rt_boxed_number_release_fresh(0x1001) == 0, "refuse wild tagged ptr");

    /* Pre-resize 70%-load overwrite path. */
    int64_t d70 = rt_dict_new(0);
    int64_t base70 = rt_heap_registry_count();
    for (int i = 0; i < 11; i++) {
        rt_dict_set_release_fresh_num(d70, rt_value_int(i), rt_value_float((double)i));
    }
    for (int r = 0; r < 500; r++) {
        for (int i = 0; i < 11; i++) {
            rt_dict_set_release_fresh_num(d70, rt_value_int(i), rt_value_float((double)(r * 100 + i)));
        }
    }
    CHECK(rt_heap_registry_count() - base70 == 11, "70%-load overwrite keeps delta == 11");
    for (int i = 0; i < 11; i++) {
        CHECK(rt_value_as_float(rt_dict_get(d70, rt_value_int(i))) == (double)(499 * 100 + i), "70%-load readback");
        CHECK(rt_dict_remove_release_fresh_num(d70, rt_value_int(i)) == 1, "70%-load remove");
    }
    CHECK(rt_heap_registry_count() == base70, "70%-load remove restores count");
}

static void check_overwrite_loops(long iters) {
    int64_t d = rt_dict_new(4);
    int64_t k1 = rt_value_int(1);
    int64_t c0 = rt_heap_registry_count();

    rt_dict_set_release_fresh_num(d, k1, rt_value_float(0.0));
    double sf = 0.0;
    for (long i = 0; i < iters; i++) {
        rt_dict_set_release_fresh_num(d, k1, rt_value_float(0.5 + (double)i));
        sf += rt_value_as_float(rt_dict_get(d, k1));
    }
    rt_dict_remove_release_fresh_num(d, k1);
    CHECK(rt_heap_registry_count() == c0, "f64 dict overwrite reg_delta == 0");
    CHECK(sf == (double)iters * (double)iters * 0.5, "f64 dict overwrite sum exact");

    rt_dict_set_release_fresh_num(d, k1, rt_value_int_wide(4000000000000000000LL));
    int64_t sw = 0;
    for (long i = 0; i < iters; i++) {
        rt_dict_set_release_fresh_num(d, k1, rt_value_int_wide(4000000000000000000LL + i));
        sw += rt_value_as_int_wide(rt_dict_get(d, k1)) - 4000000000000000000LL;
    }
    rt_dict_remove_release_fresh_num(d, k1);
    CHECK(rt_heap_registry_count() == c0, "wide int dict overwrite reg_delta == 0");
    CHECK(sw == (int64_t)iters * (iters - 1) / 2, "wide int dict overwrite sum exact");

    rt_dict_set_release_fresh_num(d, k1, rt_value_u64((int64_t)UINT64_C(0x9000000000000000)));
    uint64_t su = 0;
    for (long i = 0; i < iters; i++) {
        rt_dict_set_release_fresh_num(d, k1, rt_value_u64((int64_t)(UINT64_C(0x9000000000000000) + (uint64_t)i)));
        su += (uint64_t)rt_value_as_u64(rt_dict_get(d, k1)) - UINT64_C(0x9000000000000000);
    }
    rt_dict_remove_release_fresh_num(d, k1);
    CHECK(rt_heap_registry_count() == c0, "uint dict overwrite reg_delta == 0");
    CHECK(su == (uint64_t)iters * (uint64_t)(iters - 1) / 2, "uint dict overwrite sum exact");

    for (long i = 0; i < iters; i++) {
        int64_t k = rt_value_int(i & 7);
        rt_dict_set_release_fresh_num(d, k, rt_value_float(0.5 + (double)i));
        rt_dict_set_release_fresh_num(d, k, rt_value_int_wide(4000000000000000000LL + i));
        rt_dict_set_release_fresh_num(d, k, rt_value_u64((int64_t)(UINT64_C(0x9000000000000000) + (uint64_t)i)));
        rt_dict_remove_release_fresh_num(d, k);
    }
    CHECK(rt_heap_registry_count() == c0 && rt_dict_len(d) == 0, "insert/overwrite/remove churn clean");

    int64_t box_v = 0;
    for (long i = 0; i < iters; i++) {
        int64_t nf = rt_value_float(0.25 + (double)i);
        if (box_v != nf) rt_boxed_number_release_fresh(box_v);
        box_v = nf;
        int64_t nw = rt_value_int_wide(4000000000000000000LL + i);
        if (box_v != nw) rt_boxed_number_release_fresh(box_v);
        box_v = nw;
        int64_t nu = rt_value_u64((int64_t)(UINT64_C(0x9000000000000000) + (uint64_t)i));
        if (box_v != nu) rt_boxed_number_release_fresh(box_v);
        box_v = nu;
    }
    rt_boxed_number_release_fresh(box_v);
    CHECK(rt_heap_registry_count() == c0, "generic field overwrite reg_delta == 0");
}

int main(int argc, char** argv) {
    long iters = argc > 1 ? atol(argv[1]) : 50000;
    check_alias_and_guards();
    check_overwrite_loops(iters);
    if (failures == 0) {
        puts("PASS rt_boxed_number_release_selfcheck");
        return 0;
    }
    fprintf(stderr, "FAIL rt_boxed_number_release_selfcheck (%d failures)\n", failures);
    return 1;
}
#endif
