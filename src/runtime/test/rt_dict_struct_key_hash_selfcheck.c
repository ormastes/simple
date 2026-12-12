/* Probe: are struct dict keys found through a fieldwise-equal COPY?
 *
 * Struct values are raw registered blocks (rt_alloc / rt_struct_alloc_typed)
 * tagged TAG_HEAP. Binding a struct to a local copies it field by field into a
 * fresh rt_alloc block. rt_core_dict_hash used to mix the block ADDRESS and
 * rt_core_dict_key_eq compared struct blocks by identity, so `d[copy]` missed
 * (nil) and `d[copy] = v` stored a duplicate key. That nil was dereferenced by
 * the Stage 2 compiler (seed_for_in_struct_copy_shallow_release_stage2_segv_
 * 2026-12-12, dict_struct_key_identity_keyed_copied_key_misses_2026-09-13).
 *
 * P0 is the live control (int keys). S* are the struct rows.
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

extern void*   rt_alloc(int64_t size);
extern void*   rt_struct_alloc_typed(int64_t size, int64_t type_id);
extern int64_t rt_string_new(const uint8_t* bytes, uint64_t len);
extern int64_t rt_value_float(double value_f64);
extern int64_t rt_dict_new(int64_t cap_hint);
extern int8_t  rt_dict_set(int64_t dict, int64_t key, int64_t value);
extern int64_t rt_dict_get(int64_t dict, int64_t key);
extern int64_t rt_dict_len(int64_t dict);

static int failures = 0;

static int64_t mki(int64_t v) { return v << 3; }
static int64_t txt(const char* s) { return rt_string_new((const uint8_t*)s, (uint64_t)strlen(s)); }
static int64_t tag(void* p) { return (int64_t)((uintptr_t)p | 1u); }

/* struct Key(id: i64, name: text, scale: f64) */
static int64_t mk_key(int64_t id, const char* name, double scale, int typed) {
    int64_t* w = typed ? (int64_t*)rt_struct_alloc_typed(24, 7001) : (int64_t*)rt_alloc(24);
    w[0] = mki(id);
    w[1] = txt(name);
    w[2] = rt_value_float(scale);
    return tag(w);
}

/* The codegen copy: a fresh untyped block, fields copied word by word. */
static int64_t copy_struct(int64_t v, int64_t size) {
    int64_t* src = (int64_t*)((uintptr_t)v & ~(uintptr_t)7);
    int64_t* dst = (int64_t*)rt_alloc(size);
    memcpy(dst, src, (size_t)size);
    return tag(dst);
}

/* Deep copy of Outer(inner: Key, n: i64): the nested struct is a fresh block
 * and its text field a fresh string, so only VALUE equality can match. */
static int64_t deep_copy_outer(int64_t outer) {
    int64_t* o = (int64_t*)((uintptr_t)outer & ~(uintptr_t)7);
    int64_t* inner = (int64_t*)((uintptr_t)o[0] & ~(uintptr_t)7);
    int64_t* ni = (int64_t*)rt_alloc(24);
    ni[0] = inner[0];
    ni[1] = txt("alpha");
    ni[2] = rt_value_float(1.5);
    int64_t* no = (int64_t*)rt_alloc(16);
    no[0] = tag(ni);
    no[1] = o[1];
    return tag(no);
}

static void check(const char* label, int ok) {
    printf("%-58s %s\n", label, ok ? "PASS" : "FAIL");
    if (!ok) failures++;
}

int main(void) {
    int64_t d0 = rt_dict_new(8);
    rt_dict_set(d0, mki(5), mki(50));
    check("P0 int key control", rt_dict_get(d0, mki(5)) == mki(50));

    int64_t d = rt_dict_new(8);
    int64_t k = mk_key(42, "alpha", 1.5, 1);
    rt_dict_set(d, k, mki(100));
    check("S1 original key hits", rt_dict_get(d, k) == mki(100));

    int64_t c = copy_struct(k, 24);
    check("S2 copied key (fresh block) hits", rt_dict_get(d, c) == mki(100));

    int64_t fresh = mk_key(42, "alpha", 1.5, 0);
    check("S3 separately built equal key (fresh text/float) hits", rt_dict_get(d, fresh) == mki(100));

    rt_dict_set(d, c, mki(200));
    check("S4 insert through copy overwrites, no duplicate (len 1)", rt_dict_len(d) == 1);
    check("S4b original now reads the overwritten value", rt_dict_get(d, k) == mki(200));

    int64_t other = mk_key(43, "alpha", 1.5, 0);
    int64_t other_name = mk_key(42, "beta", 1.5, 0);
    int64_t other_scale = mk_key(42, "alpha", 2.5, 0);
    int64_t g1 = rt_dict_get(d, other);
    int64_t g2 = rt_dict_get(d, other_name);
    int64_t g3 = rt_dict_get(d, other_scale);
    check("S5 differing int/text/float field misses",
          g1 != mki(200) && g2 != mki(200) && g3 != mki(200));
    rt_dict_set(d, other, mki(300));
    check("S6 distinct key inserts a second entry (len 2)", rt_dict_len(d) == 2);

    int64_t negz = mk_key(9, "z", -0.0, 0);
    int64_t posz = mk_key(9, "z", 0.0, 0);
    rt_dict_set(d, negz, mki(400));
    check("S7 -0.0 field key found via +0.0 field key", rt_dict_get(d, posz) == mki(400));

    int64_t* ow = (int64_t*)rt_alloc(16);
    ow[0] = mk_key(1, "alpha", 1.5, 0);
    ow[1] = mki(77);
    int64_t outer = tag(ow);
    int64_t dn = rt_dict_new(8);
    rt_dict_set(dn, outer, mki(500));
    check("S8 nested struct key hits through a deep copy", rt_dict_get(dn, deep_copy_outer(outer)) == mki(500));

    /* Many struct keys: forces resize, which reuses cached hashes. */
    int64_t dm = rt_dict_new(4);
    for (int i = 0; i < 200; i++) rt_dict_set(dm, mk_key(i, "m", 0.25, 0), mki(i));
    int hits = 0;
    for (int i = 0; i < 200; i++) if (rt_dict_get(dm, mk_key(i, "m", 0.25, 1)) == mki(i)) hits++;
    printf("    (resize: %d of 200 copies hit, len %lld)\n", hits, (long long)rt_dict_len(dm));
    check("S9 200 keys after resize all hit via fresh copies", hits == 200 && rt_dict_len(dm) == 200);

    printf("RESULT: %s (%d failure(s))\n", failures ? "FAIL" : "PASS", failures);
    return failures ? 1 : 0;
}
