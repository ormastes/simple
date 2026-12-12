/* Probe: how does the C dict key raw struct/class blocks?
 *
 * Struct AND class values are raw registered blocks (rt_alloc /
 * rt_struct_alloc_typed) tagged TAG_HEAP; codegen allocates both through the
 * same path, and the runtime records no struct-vs-class kind (the typed id is
 * a name hash, and a struct copy is an untyped rt_alloc block). So the dict
 * must stay IDENTITY-keyed for these blocks: hashing them by value would merge
 * two distinct, field-equal class objects into one entry.
 *
 * ASSERTED (C*): identity semantics, the class contract.
 *   C1 two field-equal class objects stay two entries.
 *   C2 each object finds its own entry.
 *   C3 a mutated class key stays reachable (identity hash survives mutation).
 * REPORTED, NOT ASSERTED (G*): the open struct-value gap tracked by
 *   dict_struct_key_identity_keyed_copied_key_misses_2026-09-13: a field-by-
 *   field struct COPY misses and re-inserting through it duplicates the key.
 *   Closing it needs a codegen-recorded struct-only marker; when that lands,
 *   G* become asserted rows and C* must still hold for classes.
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

extern void*   rt_alloc(int64_t size);
extern int64_t rt_string_new(const uint8_t* bytes, uint64_t len);
extern int64_t rt_dict_new(int64_t cap_hint);
extern int8_t  rt_dict_set(int64_t dict, int64_t key, int64_t value);
extern int64_t rt_dict_get(int64_t dict, int64_t key);
extern int64_t rt_dict_len(int64_t dict);

static int failures = 0;

static int64_t mki(int64_t v) { return v << 3; }
static int64_t txt(const char* s) { return rt_string_new((const uint8_t*)s, (uint64_t)strlen(s)); }
static int64_t tag(void* p) { return (int64_t)((uintptr_t)p | 1u); }
static int64_t* words(int64_t v) { return (int64_t*)((uintptr_t)v & ~(uintptr_t)7); }

/* Two-field object block, exactly as codegen builds a struct or class. */
static int64_t mk_obj(int64_t id, const char* name) {
    int64_t* w = (int64_t*)rt_alloc(16);
    w[0] = mki(id);
    w[1] = txt(name);
    return tag(w);
}

/* The codegen struct copy: a fresh untyped block, fields copied word by word. */
static int64_t copy_obj(int64_t v) {
    int64_t* dst = (int64_t*)rt_alloc(16);
    memcpy(dst, words(v), 16);
    return tag(dst);
}

static void check(const char* label, int ok) {
    printf("%-56s %s\n", label, ok ? "PASS" : "FAIL");
    if (!ok) failures++;
}

int main(void) {
    int64_t d0 = rt_dict_new(8);
    rt_dict_set(d0, mki(5), mki(50));
    check("P0 int key control", rt_dict_get(d0, mki(5)) == mki(50));

    int64_t d = rt_dict_new(8);
    int64_t a = mk_obj(1, "node");
    int64_t b = mk_obj(1, "node");
    rt_dict_set(d, a, mki(10));
    rt_dict_set(d, b, mki(20));
    check("C1 two field-equal class objects stay two entries", rt_dict_len(d) == 2);
    check("C2 each object finds its own entry",
          rt_dict_get(d, a) == mki(10) && rt_dict_get(d, b) == mki(20));
    words(a)[0] = mki(99);
    check("C3 mutated class key stays reachable", rt_dict_get(d, a) == mki(10));

    int64_t ds = rt_dict_new(8);
    int64_t k = mk_obj(42, "alpha");
    rt_dict_set(ds, k, mki(100));
    int64_t c = copy_obj(k);
    int copy_hit = rt_dict_get(ds, c) == mki(100);
    rt_dict_set(ds, c, mki(200));
    printf("G1 struct copy lookup (known gap, not asserted)          %s\n",
           copy_hit ? "hit" : "miss");
    printf("G2 insert via struct copy (known gap, not asserted)      len=%lld\n",
           (long long)rt_dict_len(ds));

    printf("RESULT: %s (%d failure(s))\n", failures ? "FAIL" : "PASS", failures);
    return failures ? 1 : 0;
}
