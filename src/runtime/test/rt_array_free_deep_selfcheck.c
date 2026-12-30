/* Self-check for rt_array_free_deep -- the deep (recursive) array free.
 *
 * rt_array_free is shallow: it drops the outer buffer and leaks every heap
 * element. rt_array_free_deep recurses, but only into structures it can PROVE
 * are exclusively owned trees of registered arrays and non-shared strings; it
 * refuses everything else, and a refusal must free NOTHING (all-or-nothing).
 *
 * The cases that actually bite:
 *   - case 3/4: an element from the process-wide short-string cache or the
 *     literal intern table must refuse the WHOLE call, and must leave both the
 *     string and the array fully intact and still usable afterwards.
 *   - case 6: aliasing. RuntimeValue is Copy over a u64, so an element can be a
 *     duplicate or the array itself. Freeing such a structure double-frees.
 *   - case 9: probe-chain integrity across the tombstoned immortal registry and
 *     the swap-remove array registry -- free every other structure out of a
 *     large batch, then prove every survivor is still readable AND still
 *     freeable. A truncating erase strands survivors and fails here.
 *
 * Build + run (the runtime dir holds mutually-exclusive alternative TUs):
 *   gcc -std=gnu11 -O1 -w -Wl,-z,muldefs -o /tmp/rtaf \
 *     src/runtime/test/rt_array_free_deep_selfcheck.c \
 *     $(ls src/runtime/*.c | grep -vE \
 *       'hosted_cocoa|hosted_win32|directx|openssl|wasm|audio|font|image|sdl2|runtime_time') \
 *     -lm -lpthread -ldl -lsqlite3 && /tmp/rtaf
 */
#include <stdio.h>
#include <string.h>
#include <stdint.h>

typedef struct SplArray SplArray;

extern int64_t rt_string_new(const uint8_t* bytes, uint64_t len);
extern int64_t rt_string_new_literal(const uint8_t* bytes, uint64_t len);
extern int64_t rt_string_free(int64_t value);
extern int64_t rt_string_len(int64_t value);
extern int64_t rt_heap_registry_count(void);

extern SplArray* rt_array_new(int64_t cap);
extern SplArray* rt_array_new_with_cap_u64(int64_t cap);
extern SplArray* rt_byte_array_new_len(uint64_t len);
extern int8_t rt_array_push(SplArray* array, int64_t value);
extern void rt_array_set(SplArray* array, int64_t idx, int64_t value);
extern int64_t rt_array_get(SplArray* array, int64_t idx);
extern int64_t rt_array_len(SplArray* array);
extern void rt_array_free(SplArray* array);
extern int64_t rt_array_free_deep(int64_t value);
extern int64_t rt_array_free_deep_numbers(int64_t value);
extern int64_t rt_enum_new(int32_t enum_id, int32_t discriminant, int64_t payload);
extern int64_t rt_slice(int64_t value, int64_t start, int64_t end, int64_t step);
extern SplArray* rt_array_concat(SplArray* a, SplArray* b);
extern SplArray* rt_array_copy(SplArray* a);
extern SplArray* rt_array_repeat(int64_t value, int64_t count);
extern int8_t rt_array_extend_i64(int64_t dst, int64_t src, int64_t count);
extern int64_t rt_array_write_span(SplArray* dst, SplArray* src, int64_t dst_off, int64_t src_off, int64_t count);
extern int64_t rt_array_take(int64_t array, int64_t n);
extern int64_t rt_take(int64_t receiver, int64_t n);
extern int64_t rt_drop(int64_t receiver, int64_t n);
extern int64_t rt_dict_new(int64_t cap_hint);
extern int8_t rt_dict_set(int64_t dict, int64_t key, int64_t value);
extern int64_t rt_dict_values(int64_t dict);
extern int8_t rt_rc_share(int64_t value);
extern int64_t rt_rc_share_fresh_value(int64_t value);
extern int64_t rt_rc_release_value(int64_t value);
extern int64_t rt_value_float(double value);
extern double  rt_value_as_float(int64_t value);
extern int64_t rt_value_int_wide(int64_t value);
extern int64_t rt_value_as_int_wide(int64_t value);
extern int64_t rt_value_u64(int64_t bits);
extern int64_t rt_value_as_u64(int64_t value);
extern int64_t rt_boxed_number_release_fresh(int64_t value);
extern int8_t  rt_rc_share(int64_t value);
extern int8_t  rt_rc_release(int64_t value);
extern int64_t rt_num_box_rc_share_fresh(int64_t value);
extern int64_t rt_num_box_rc_retain(int64_t value);
extern int64_t rt_num_box_rc_release(int64_t value);
extern int8_t  rt_transient_array_scope_begin(void);
extern int8_t  rt_transient_array_scope_end(void);

static int failures = 0;

static void check(int cond, const char* what) {
    if (cond) {
        printf("  ok   %s\n", what);
    } else {
        printf("  FAIL %s\n", what);
        failures++;
    }
}

static int64_t mkstr(const char* s) {
    return rt_string_new((const uint8_t*)s, (uint64_t)strlen(s));
}

static int64_t handle(SplArray* a) {
    return (int64_t)(uintptr_t)a;
}

int main(void) {
    /* ---- 1. trivially-safe tier: a packed [u8] has no heap elements ---- */
    int64_t base = rt_heap_registry_count();
    SplArray* bytes = rt_byte_array_new_len(4096);
    check(rt_heap_registry_count() == base + 1, "byte array registers (+1)");
    check(rt_array_free_deep(handle(bytes)) == 1, "packed [u8] deep-freed");
    check(rt_heap_registry_count() == base, "registry back to baseline");

    /* ---- 2. double free refused, with no second decrement ---- */
    int64_t after = rt_heap_registry_count();
    check(rt_array_free_deep(handle(bytes)) == 0, "double deep-free refused");
    check(rt_heap_registry_count() == after, "refused free does not decrement");
    check(rt_array_free_deep(0) == 0, "nil refused");
    int64_t lone = mkstr("a string is not an array root");
    check(rt_array_free_deep(lone) == 0, "string root refused (belongs to rt_string_free)");
    check(rt_string_free(lone) == 1, "that string is still intact and freeable");

    /* ---- 3. an element from the process-wide short-string cache refuses ----
     *  len<=1 strings are handed out repeatedly, so freeing one corrupts every
     *  other holder. The refusal must be TOTAL: the array survives too. */
    base = rt_heap_registry_count();
    SplArray* with_shared = rt_array_new(4);
    int64_t shared = mkstr("x");
    int64_t owned = mkstr("an owned element that would have been freed");
    rt_array_push(with_shared, owned);
    rt_array_push(with_shared, shared);
    int64_t peak = rt_heap_registry_count();
    check(rt_array_free_deep(handle(with_shared)) == 0, "array holding a cached string refused");
    check(rt_heap_registry_count() == peak, "refusal freed nothing (count unchanged)");
    check(rt_string_len(shared) == 1, "cached string still usable");
    check(rt_string_len(owned) == (int64_t)strlen("an owned element that would have been freed"),
          "the freeable sibling element was NOT freed either (all-or-nothing)");
    check(rt_array_len(with_shared) == 2, "the array itself survived the refusal");
    /* drop the shared element and it becomes freeable */
    rt_array_set(with_shared, 1, 0);
    check(rt_array_free_deep(handle(with_shared)) == 1, "same array frees once the cached element is gone");
    /* exactly 2 of the 3 registrations go away: the array and the owned string.
     * The cached "x" stays registered forever by design -- it is process-wide
     * and unowned, which is the whole reason the refusal above exists. */
    check(rt_heap_registry_count() == peak - 2, "array + owned string reclaimed, cached string still registered");
    check(rt_string_len(shared) == 1, "cached string outlived the array that referenced it");
    (void)base;

    /* ---- 4. interned literal elements refuse the same way ---- */
    static const uint8_t lit[] = "an interned literal inside an array";
    base = rt_heap_registry_count();
    SplArray* with_lit = rt_array_new(4);
    rt_array_push(with_lit, rt_string_new_literal(lit, sizeof(lit) - 1));
    peak = rt_heap_registry_count();
    check(rt_array_free_deep(handle(with_lit)) == 0, "array holding an interned literal refused");
    check(rt_heap_registry_count() == peak, "literal refusal freed nothing");
    check(rt_string_new_literal(lit, sizeof(lit) - 1) == rt_array_get(with_lit, 0),
          "literal interning still returns the same live object");
    rt_array_free(with_lit); /* shallow: the literal must outlive it */
    check(rt_string_len(rt_string_new_literal(lit, sizeof(lit) - 1)) == (int64_t)(sizeof(lit) - 1),
          "interned literal intact after the array went away");

    /* ---- 5. NESTED array: outer -> inner [u8] + inner generic + string ---- */
    base = rt_heap_registry_count();
    SplArray* outer = rt_array_new(4);
    SplArray* inner_bytes = rt_byte_array_new_len(64);
    SplArray* inner_generic = rt_array_new(4);
    rt_array_push(inner_generic, mkstr("a deeply nested owned string element"));
    rt_array_push(outer, handle(inner_bytes));
    rt_array_push(outer, handle(inner_generic));
    rt_array_push(outer, mkstr("a string held directly by the outer array"));
    rt_array_push(outer, 12345 << 3); /* a tagged immediate: nothing to free */
    check(rt_heap_registry_count() == base + 5, "nested structure registered 5 objects");
    check(rt_array_free_deep(handle(outer)) == 1, "nested structure deep-freed");
    check(rt_heap_registry_count() == base, "all 5 nodes reclaimed, none stranded");

    /* ---- 6. aliasing and self-reference must refuse ---- */
    base = rt_heap_registry_count();
    SplArray* dup_holder = rt_array_new(4);
    SplArray* shared_child = rt_array_new(4);
    rt_array_push(dup_holder, handle(shared_child));
    rt_array_push(dup_holder, handle(shared_child)); /* same pointer twice */
    peak = rt_heap_registry_count();
    check(rt_array_free_deep(handle(dup_holder)) == 0, "duplicated child pointer refused");
    check(rt_heap_registry_count() == peak, "alias refusal freed nothing");
    check(rt_array_len(shared_child) == 0, "the aliased child is still live");
    rt_array_set(dup_holder, 1, 0);
    check(rt_array_free_deep(handle(dup_holder)) == 1, "frees once the duplicate is cleared");

    SplArray* selfref = rt_array_new(4);
    rt_array_push(selfref, handle(selfref)); /* cycle: contains itself */
    peak = rt_heap_registry_count();
    check(rt_array_free_deep(handle(selfref)) == 0, "self-referential array refused (no infinite walk)");
    check(rt_heap_registry_count() == peak, "cycle refusal freed nothing");
    rt_array_free(selfref);

    /* ---- 7. non-array/non-string heap elements refuse rather than strand ----
     *  A boxed enum is a registered, owned object this primitive has no free
     *  path for. Dropping the buffer would make it permanently unreachable. */
    base = rt_heap_registry_count();
    SplArray* with_enum = rt_array_new(4);
    rt_array_push(with_enum, rt_enum_new(7, 1, 42));
    peak = rt_heap_registry_count();
    check(rt_array_free_deep(handle(with_enum)) == 0, "array holding a boxed enum refused");
    check(rt_heap_registry_count() == peak, "enum refusal freed nothing");
    rt_array_free(with_enum);

    /* ---- 8. packed u64 array: raw payloads may alias the HEAP tag bits, and
     *  that is fine -- a U64_PACKED buffer holds no heap references at all. */
    base = rt_heap_registry_count();
    SplArray* packed = rt_array_new_with_cap_u64(8);
    rt_array_push(packed, (int64_t)0x7f1122334455aa01LL); /* low bits 0b001 */
    rt_array_push(packed, (int64_t)0x00005566778899f9LL);
    check(rt_array_free_deep(handle(packed)) == 1, "u64-packed array deep-freed despite tag-aliasing payloads");
    check(rt_heap_registry_count() == base, "u64-packed reclaimed");

    /* ---- 9. PROBE-CHAIN INTEGRITY across both registries ----
     *  Build many outer arrays, each owning a byte array and a unique string,
     *  free every other structure, then prove every survivor is still readable
     *  AND still freeable. Catches a truncating (tombstone-less) erase in the
     *  immortal table and a mis-ordered swap-remove in the array registry. */
    enum { N = 1024 };
    static SplArray* roots[N];
    char buf[80];
    base = rt_heap_registry_count();
    for (int i = 0; i < N; i++) {
        SplArray* r = rt_array_new(4);
        SplArray* payload = rt_byte_array_new_len(16);
        snprintf(buf, sizeof buf, "probe-chain-deep-free-element-%d", i);
        rt_array_push(r, handle(payload));
        rt_array_push(r, mkstr(buf));
        roots[i] = r;
    }
    peak = rt_heap_registry_count();
    check(peak == base + 3 * N, "batch registered 3 objects per structure");

    int freed = 0;
    for (int i = 0; i < N; i += 2) {
        if (rt_array_free_deep(handle(roots[i])) == 1) freed++;
    }
    check(freed == N / 2, "every even-indexed structure deep-freed");
    check(rt_heap_registry_count() == peak - 3 * freed, "registry dropped by exactly 3 per freed structure");

    int survivors_ok = 1;
    for (int i = 1; i < N; i += 2) {
        snprintf(buf, sizeof buf, "probe-chain-deep-free-element-%d", i);
        if (rt_array_len(roots[i]) != 2) { survivors_ok = 0; break; }
        if (rt_array_len((SplArray*)(uintptr_t)rt_array_get(roots[i], 0)) != 16) { survivors_ok = 0; break; }
        if (rt_string_len(rt_array_get(roots[i], 1)) != (int64_t)strlen(buf)) { survivors_ok = 0; break; }
    }
    check(survivors_ok, "all survivors (and their nested elements) still readable");

    int refreed = 0;
    for (int i = 1; i < N; i += 2) {
        if (rt_array_free_deep(handle(roots[i])) == 1) refreed++;
    }
    check(refreed == N / 2, "every survivor still found in both registries and freed");
    check(rt_heap_registry_count() == base, "whole batch reclaimed, nothing stranded");

    /* ---- 10. the tables still work after all that churn ---- */
    SplArray* post = rt_array_new(4);
    rt_array_push(post, mkstr("post-churn allocation must still register and free"));
    check(rt_array_free_deep(handle(post)) == 1, "post-churn structure frees");

    /* ---- 11. boxed numeric leaves: rt_array_free_deep MUST refuse;
     *  dedicated rt_array_free_deep_numbers reclaims slab/malloc floats,
     *  wide ints, and uints ---- */
    base = rt_heap_registry_count();
    SplArray* nums = rt_array_new(8);
    int64_t bf = rt_value_float(3.141592653589793);
    int64_t bw = rt_value_int_wide(4000000000000000123LL);
    int64_t bu = rt_value_u64((int64_t)UINT64_C(0x9000000000000042));
    rt_array_push(nums, bf);
    rt_array_push(nums, bw);
    rt_array_push(nums, bu);
    rt_array_push(nums, 12345 << 3);
    check(rt_heap_registry_count() == base + 4, "array + 3 boxed numbers registered");
    check(rt_array_free_deep(handle(nums)) == 0, "rt_array_free_deep refuses boxed numeric leaves (P0-1 invariant)");
    check(rt_heap_registry_count() == base + 4, "rt_array_free_deep refusal freed nothing");
    check(rt_array_free_deep_numbers(handle(nums)) == 1, "rt_array_free_deep_numbers reclaims boxed float/wide-int/uint");
    check(rt_heap_registry_count() == base, "all boxed numbers and array reclaimed");
    check(rt_boxed_number_release_fresh(bf) == 0, "freed float box refuses second release");
    check(rt_boxed_number_release_fresh(bw) == 0, "freed wide-int box refuses second release");
    check(rt_boxed_number_release_fresh(bu) == 0, "freed uint box refuses second release");

    /* ---- 12. duplicated boxed number pointer inside one array refuses ---- */
    base = rt_heap_registry_count();
    SplArray* dup_num = rt_array_new(4);
    int64_t shared_f = rt_value_float(2.718281828459045);
    rt_array_push(dup_num, shared_f);
    rt_array_push(dup_num, shared_f);
    peak = rt_heap_registry_count();
    check(rt_array_free_deep_numbers(handle(dup_num)) == 0, "duplicated boxed float pointer refused");
    check(rt_heap_registry_count() == peak, "duplicated float refusal freed nothing");
    check(rt_value_as_float(shared_f) == 2.718281828459045, "aliased float still readable");
    rt_array_set(dup_num, 1, 0);
    check(rt_array_free_deep_numbers(handle(dup_num)) == 1, "frees once duplicate float slot cleared");
    check(rt_heap_registry_count() == base, "deduped float array reclaimed");

    /* ---- 13. RC-rooted boxed numbers must refuse (all-or-nothing) ---- */
    {
        int64_t rc_boxes[3];
        rc_boxes[0] = rt_value_float(7.5);
        rc_boxes[1] = rt_value_int_wide(5000000000000000777LL);
        rc_boxes[2] = rt_value_u64((int64_t)UINT64_C(0xa000000000000099));
        for (int i = 0; i < 3; i++) {
            SplArray* holder = rt_array_new(4);
            int64_t sibling_f = rt_value_float(1.25);
            check(rt_rc_share(rc_boxes[i]) == 1, "rc_share roots boxed number");
            rt_array_push(holder, sibling_f);
            rt_array_push(holder, rc_boxes[i]);
            peak = rt_heap_registry_count();
            check(rt_array_free_deep_numbers(handle(holder)) == 0, "rc-rooted boxed number refuses deep_numbers");
            check(rt_heap_registry_count() == peak, "rc-rooted refusal freed nothing");
            rt_array_set(holder, 1, 0);
            check(rt_array_free_deep_numbers(handle(holder)) == 1, "holder + sibling free once rc box removed");
            check(rt_rc_release(rc_boxes[i]) == 1, "rc_release frees rooted box cleanly");
        }
        check(rt_value_as_float(rt_value_float(1.5)) == 1.5, "float boxing healthy after rc tests");
    }

    /* ---- 13b. Wave 5C num-RC rc==1 sole-owner array: reclaimed completely ---- */
    {
        base = rt_heap_registry_count();
        SplArray* holder = rt_array_new(4);
        int64_t nf = rt_value_float(8.5);
        int64_t nw = rt_value_int_wide(5000000000000000888LL);
        int64_t nu = rt_value_u64((int64_t)UINT64_C(0xa0000000000000aa));
        check(rt_num_box_rc_share_fresh(nf) == 1, "num_box_rc_share_fresh float rc==1");
        check(rt_num_box_rc_share_fresh(nw) == 1, "num_box_rc_share_fresh wide int rc==1");
        check(rt_num_box_rc_share_fresh(nu) == 1, "num_box_rc_share_fresh uint rc==1");
        rt_array_push(holder, nf);
        rt_array_push(holder, nw);
        rt_array_push(holder, nu);
        check(rt_heap_registry_count() == base + 4, "rc==1 array + 3 num-rc boxes registered");
        check(rt_array_free_deep_numbers(handle(holder)) == 1, "num-rc rc==1 sole-owner array reclaimed by deep_numbers");
        check(rt_heap_registry_count() == base, "all rc==1 num-rc boxes and array reclaimed");
        check(rt_num_box_rc_release(nf) == 0, "reclaimed rc==1 float no longer in num-rc table");
        check(rt_num_box_rc_release(nw) == 0, "reclaimed rc==1 wide int no longer in num-rc table");
        check(rt_num_box_rc_release(nu) == 0, "reclaimed rc==1 uint no longer in num-rc table");
    }

    /* ---- 13c. Wave 5C num-RC rc==2 shared with live caller: decrements rc to 1, stays alive ---- */
    {
        base = rt_heap_registry_count();
        SplArray* holder = rt_array_new(4);
        int64_t sf = rt_value_float(12.25);
        int64_t sw = rt_value_int_wide(5000000000000000999LL);
        int64_t su = rt_value_u64((int64_t)UINT64_C(0xa0000000000000bb));
        int64_t unrooted = rt_value_float(2.25);
        check(rt_num_box_rc_share_fresh(sf) == 1 && rt_num_box_rc_retain(sf) == 1, "float rc==2");
        check(rt_num_box_rc_share_fresh(sw) == 1 && rt_num_box_rc_retain(sw) == 1, "wide int rc==2");
        check(rt_num_box_rc_share_fresh(su) == 1 && rt_num_box_rc_retain(su) == 1, "uint rc==2");
        rt_array_push(holder, unrooted);
        rt_array_push(holder, sf);
        rt_array_push(holder, sw);
        rt_array_push(holder, su);
        check(rt_array_free_deep_numbers(handle(holder)) == 1, "num-rc rc==2 array frees array+unrooted and decrements shared boxes");
        check(rt_heap_registry_count() == base + 3, "3 shared rc==2 boxes remain alive at rc==1");
        check(rt_value_as_float(sf) == 12.25, "shared float still intact after deep_numbers");
        check(rt_value_as_int_wide(sw) == 5000000000000000999LL, "shared wide int still intact after deep_numbers");
        check((uint64_t)rt_value_as_u64(su) == UINT64_C(0xa0000000000000bb), "shared uint still intact after deep_numbers");
        check(rt_num_box_rc_release(sf) == 1, "caller final release frees shared float");
        check(rt_num_box_rc_release(sw) == 1, "caller final release frees shared wide int");
        check(rt_num_box_rc_release(su) == 1, "caller final release frees shared uint");
        check(rt_heap_registry_count() == base, "all shared boxes reclaimed after caller release");
        check(rt_num_box_rc_release(sf) == 0, "second caller release refused");
    }

    /* ---- 14. transient-scoped boxed numbers must refuse (scope owns them) ---- */
    {
        SplArray* outer_unscoped = rt_array_new(4);
        int64_t unscoped_f = rt_value_float(6.25);
        rt_array_push(outer_unscoped, unscoped_f);
        base = rt_heap_registry_count();
        check(rt_transient_array_scope_begin() == 1, "transient scope begin");
        int64_t sf = rt_value_float(9.5);
        int64_t sw = rt_value_int_wide(6000000000000000001LL);
        int64_t su = rt_value_u64((int64_t)UINT64_C(0xb000000000000001));
        rt_array_push(outer_unscoped, sf);
        rt_array_push(outer_unscoped, sw);
        rt_array_push(outer_unscoped, su);
        peak = rt_heap_registry_count();
        check(rt_array_free_deep_numbers(handle(outer_unscoped)) == 0, "transient-scoped boxed numbers refuse deep_numbers");
        check(rt_heap_registry_count() == peak, "transient-scoped refusal freed nothing");
        rt_array_set(outer_unscoped, 1, 0);
        rt_array_set(outer_unscoped, 2, 0);
        rt_array_set(outer_unscoped, 3, 0);
        check(rt_transient_array_scope_end() == 1, "transient scope end reclaims scoped boxes");
        check(rt_heap_registry_count() == base, "all 3 transient-scoped boxes reclaimed by scope");
        check(rt_array_free_deep_numbers(handle(outer_unscoped)) == 1, "outer unscoped array + float now free cleanly");
    }

    /* ---- 15. non-numeric heap elements (owned string, shared string, nested array)
     *  must ALL refuse rt_array_free_deep_numbers cleanly ---- */
    {
        SplArray* mixed = rt_array_new(4);
        int64_t mf = rt_value_float(42.5);
        int64_t ms = mkstr("z");
        rt_array_push(mixed, ms);
        rt_array_push(mixed, mf);
        peak = rt_heap_registry_count();
        check(rt_array_free_deep_numbers(handle(mixed)) == 0, "mixed shared-string + float refuses deep_numbers");
        check(rt_heap_registry_count() == peak, "mixed refusal freed nothing");
        check(rt_string_len(ms) == 1 && rt_value_as_float(mf) == 42.5, "both shared string and float intact");
        rt_array_free(mixed);
        check(rt_boxed_number_release_fresh(mf) == 1, "float still freeable after shallow array free");
        check(rt_string_len(ms) == 1, "shared string still intact");

        SplArray* with_owned_str = rt_array_new(4);
        int64_t os = mkstr("owned string must never be freed by deep_numbers");
        rt_array_push(with_owned_str, os);
        peak = rt_heap_registry_count();
        check(rt_array_free_deep_numbers(handle(with_owned_str)) == 0, "owned string refuses deep_numbers");
        check(rt_heap_registry_count() == peak, "owned string refusal freed nothing");
        check(rt_string_len(os) > 0, "owned string still readable");
        rt_array_free(with_owned_str);
        check(rt_string_free(os) == 1, "owned string still freeable afterwards");

        SplArray* with_nested = rt_array_new(4);
        SplArray* inner = rt_array_new(2);
        rt_array_push(with_nested, handle(inner));
        peak = rt_heap_registry_count();
        check(rt_array_free_deep_numbers(handle(with_nested)) == 0, "nested array refuses deep_numbers");
        check(rt_heap_registry_count() == peak, "nested array refusal freed nothing");
        check(rt_array_len(inner) == 0, "inner array still live");
        rt_array_free(with_nested);
        rt_array_free(inner);
    }

    /* ---- 16. RC=3 num-rc cascade, RC dict no double-release, and tagged-slot
     *  array/dict copier num-rc retention ---- */
    {
        /* RC=3 rooted array cascades into num-rc boxes: rc==1 freed, rc==2 survives */
        base = rt_heap_registry_count();
        SplArray* rc3_arr = rt_array_new(4);
        check(rt_rc_share_fresh_value(handle(rc3_arr)) == 1, "rc3_arr rc-rooted");
        int64_t rc3_f1 = rt_value_float(9.25);
        check(rt_num_box_rc_share_fresh(rc3_f1) == 1, "rc3_f1 num-rc rooted");
        int64_t rc3_f2 = rt_value_float(11.75);
        check(rt_num_box_rc_share_fresh(rc3_f2) == 1, "rc3_f2 num-rc rooted");
        check(rt_num_box_rc_retain(rc3_f2) == 1, "rc3_f2 retained for outer holder");
        rt_array_push(rc3_arr, rc3_f1);
        rt_array_push(rc3_arr, rc3_f2);
        check(rt_rc_release_value(handle(rc3_arr)) == 1, "rc3_arr released via rt_rc_release_value");
        check(rt_heap_registry_count() == base + 1, "rc3 cascade freed rc==1 box and kept outer rc==2 box");
        check(rt_value_as_float(rc3_f2) == 11.75, "outer rc3_f2 float intact");
        check(rt_num_box_rc_release(rc3_f2) == 1, "outer rc3_f2 released");
        check(rt_heap_registry_count() == base, "rc3 + num-rc cascade reclaimed completely");

        /* Tagged-word slot copiers retain num-rc boxes so freeing clones never UAFs caller */
        base = rt_heap_registry_count();
        SplArray* src_wide = rt_array_new(4);
        int64_t wide_val = rt_value_int_wide((int64_t)1LL << 60);
        check(rt_num_box_rc_share_fresh(wide_val) == 1, "wide_val num-rc rooted");
        rt_array_push(src_wide, wide_val);
        SplArray* src_wide2 = rt_array_new(4);
        int64_t wide_val2 = rt_value_int_wide(((int64_t)1LL << 60) + 7);
        check(rt_num_box_rc_share_fresh(wide_val2) == 1, "wide_val2 num-rc rooted");
        rt_array_push(src_wide2, wide_val2);

        int64_t sliced = rt_slice(handle(src_wide), 0, 1, 1);
        SplArray* concated = rt_array_concat(src_wide, src_wide2);
        SplArray* copied_arr = rt_array_copy(src_wide);
        check(rt_num_box_rc_retain(wide_val) == 1, "caller retains once before rt_array_repeat");
        SplArray* repeated = rt_array_repeat(wide_val, 4);
        check(rt_rc_share_fresh_value(handle(repeated)) == 1, "repeated rc-rooted for 4-slot cascade");
        SplArray* extended = rt_array_new(2);
        check(rt_array_extend_i64(handle(extended), handle(src_wide), -1) == 1 && rt_array_len(extended) == 1,
              "rt_array_extend_i64 copied 1 element");
        SplArray* spanned = rt_array_new(2);
        rt_array_push(spanned, 0);
        check(rt_array_write_span(spanned, src_wide, 0, 0, 1) == 1, "rt_array_write_span succeeded");
        int64_t taken_arr = rt_array_take(handle(src_wide), 1);
        int64_t taken_gen = rt_take(handle(src_wide), 1);
        int64_t dropped_gen = rt_drop(handle(src_wide), 0);

        check(rt_array_free_deep_numbers(sliced) == 1, "sliced wide array deep-freed");
        check(rt_array_free_deep_numbers(handle(concated)) == 1, "concat wide array deep-freed");
        check(rt_array_free_deep_numbers(handle(copied_arr)) == 1, "copied wide array deep-freed");
        check(rt_rc_release_value(handle(repeated)) == 1, "repeated 4-slot wide array rc-released");
        check(rt_array_free_deep_numbers(handle(extended)) == 1, "extended wide array deep-freed");
        check(rt_array_free_deep_numbers(handle(spanned)) == 1, "write_span wide array deep-freed");
        check(rt_array_free_deep_numbers(taken_arr) == 1, "rt_array_take wide array deep-freed");
        check(rt_array_free_deep_numbers(taken_gen) == 1, "rt_take wide array deep-freed");
        check(rt_array_free_deep_numbers(dropped_gen) == 1, "rt_drop wide array deep-freed");
        check(rt_value_as_int_wide(rt_array_get(src_wide, 0)) == ((int64_t)1LL << 60),
              "caller src_wide element survived all clone deep-frees");
        check(rt_value_as_int_wide(rt_array_get(src_wide2, 0)) == (((int64_t)1LL << 60) + 7),
              "caller src_wide2 element survived concat deep-free");
        check(rt_array_free_deep_numbers(handle(src_wide)) == 1, "caller src_wide deep-freed");
        check(rt_array_free_deep_numbers(handle(src_wide2)) == 1, "caller src_wide2 deep-freed");
        check(rt_heap_registry_count() == base, "all cloned wide arrays and boxes reclaimed");

        /* RC-rooted RtCoreDict with num-rc float (rc==2): rt_dict_values retains
         * its own count, and rt_rc_release_value decrements dict's count ONCE. */
        base = rt_heap_registry_count();
        int64_t d_rc = rt_dict_new(4);
        int64_t d_f = rt_value_float(42.5);
        check(rt_num_box_rc_share_fresh(d_f) == 1, "d_f num-rc rooted");
        check(rt_dict_set(d_rc, 8, d_f) == 1, "dict stores d_f (retains rc 1->2)");
        int64_t d_vals = rt_dict_values(d_rc);
        check(rt_array_free_deep_numbers(d_vals) == 1, "rt_dict_values deep-freed without dropping dict count");
        check(rt_rc_share(d_rc) == 1, "dict shared as rc root");
        check(rt_rc_release_value(d_rc) == 1, "dict released via rt_rc_release_value");
        check(rt_heap_registry_count() == base + 1, "dict freed while outer d_f (rc==1) survived");
        check(rt_value_as_float(d_f) == 42.5, "outer d_f still readable after rc-dict release");
        check(rt_num_box_rc_release(d_f) == 1, "outer d_f released cleanly");
        check(rt_heap_registry_count() == base, "rc-dict + num-rc float reclaimed with no double-release");
    }

    printf("%s (%d failure%s)\n", failures ? "SELFCHECK FAILED" : "SELFCHECK PASSED",
           failures, failures == 1 ? "" : "s");
    return failures ? 1 : 0;
}
