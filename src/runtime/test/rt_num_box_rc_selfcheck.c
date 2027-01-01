/* Standalone selfcheck for dedicated boxed-number side-table RC
 * (rt_num_box_rc_share_fresh / rt_num_box_rc_retain / rt_num_box_rc_release)
 * and dict ownership in src/runtime/runtime_native.c.
 *
 * Bug: doc/08_tracking/bug/db/native_replaced_boxed_number_never_freed_2026-12-26.sdn
 *
 * Build + run (plain and ASan/UBSan):
 *   cc -std=gnu11 -O1 -o /tmp/rt_num_box_rc_selfcheck \
 *       src/runtime/test/rt_num_box_rc_selfcheck.c -lm -lpthread \
 *       -Wl,--unresolved-symbols=ignore-all && /tmp/rt_num_box_rc_selfcheck
 *   clang -std=gnu11 -O1 -fsanitize=address,undefined -fno-omit-frame-pointer \
 *       -o /tmp/rt_num_box_rc_asan src/runtime/test/rt_num_box_rc_selfcheck.c \
 *       -lm -lpthread -Wl,--unresolved-symbols=ignore-all && /tmp/rt_num_box_rc_asan
 */
#include "../runtime_native.c"
#include <math.h>
#include <stdio.h>

_Static_assert(sizeof(RtCoreFloat) == 16, "RtCoreFloat size invariant");
_Static_assert(sizeof(RtCoreWideInt) == 16, "RtCoreWideInt size invariant");
_Static_assert(sizeof(RtCoreUInt) == 16, "RtCoreUInt size invariant");

static int failures = 0;

static void check(int ok, const char* what) {
    if (!ok) {
        failures++;
        printf("FAIL: %s\n", what);
    }
}

static size_t num_rc_len(void) {
    return __atomic_load_n(&rt_core_num_rc_table.len, __ATOMIC_ACQUIRE);
}

static int64_t live_reg_count(void) {
    return (int64_t)atomic_load_explicit(&rt_core_heap_registry_count, memory_order_relaxed);
}

int main(void) {
    /* 1. Immediate / non-number values rejected lock-free */
    {
        int64_t imm = rt_value_int(42);
        int64_t nil_v = rt_core_nil();
        int64_t str_v = rt_string_new((const uint8_t*)"hello_num_rc", 12);
        int64_t arr_v = (int64_t)(uintptr_t)rt_array_new(4);
        int64_t dict_v = rt_dict_new(4);
        check(rt_num_box_rc_share_fresh(imm) == 0, "imm share_fresh == 0");
        check(rt_num_box_rc_retain(imm) == 0, "imm retain == 0");
        check(rt_num_box_rc_release(imm) == 0, "imm release == 0");
        check(rt_num_box_rc_share_fresh(nil_v) == 0, "nil share_fresh == 0");
        check(rt_num_box_rc_share_fresh(str_v) == 0, "string share_fresh == 0");
        check(rt_num_box_rc_share_fresh(arr_v) == 0, "array share_fresh == 0");
        check(rt_num_box_rc_share_fresh(dict_v) == 0, "dict share_fresh == 0");
        check(num_rc_len() == 0, "num_rc_table empty after non-number probes");
    }

    /* 2. 1,000,000+ overwrites of slab RtCoreFloat in Dict -> bounded count, 0 leaks */
    {
        int64_t d = rt_dict_new(8);
        int64_t k = rt_value_int(1);
        int64_t f0 = rt_value_float(0.0);
        check(rt_num_box_rc_share_fresh(f0) == 1, "f0 share_fresh == 1");
        check(rt_num_box_rc_share_fresh(f0) == 0, "duplicate share_fresh refused");
        check(rt_dict_set(d, k, f0) == 1, "dict set f0");
        check(rt_num_box_rc_release(f0) == 1, "caller drops f0 after dict retain");
        int64_t base_reg = live_reg_count();
        size_t base_rc = num_rc_len();
        check(base_rc == 1, "exactly 1 num-rc entry after initial insert");

        double acc = 0.0;
        const int N = 1000000;
        for (int i = 0; i < N; i++) {
            int64_t fv = rt_value_float(0.5 + (double)i);
            rt_num_box_rc_share_fresh(fv);
            rt_dict_set(d, k, fv);
            rt_num_box_rc_release(fv);
            int64_t got = rt_dict_get(d, k);
            acc += rt_value_as_float(got);
        }
        int64_t after_reg = live_reg_count();
        size_t after_rc = num_rc_len();
        check(after_reg == base_reg, "1M float overwrites: live registry delta == 0");
        check(after_rc == 1, "1M float overwrites: num_rc_table len == 1");
        check(fabs(rt_value_as_float(rt_dict_get(d, k)) - (0.5 + (double)(N - 1))) < 1e-9,
              "1M float overwrites: final value exact");
        check(acc > 0.0, "1M float overwrites: accumulator nonzero");

        check(rt_dict_clear(d) == 1, "dict clear after 1M float overwrites");
        check(num_rc_len() == 0, "num_rc_table len == 0 after clear");
        check(live_reg_count() == base_reg - 1, "final float reclaimed on clear");
    }

    /* 3. Heap-fallback (malloc'd) RtCoreFloat inside transient scope */
    {
        check(rt_transient_array_scope_begin() == 1, "scope begin for malloc float");
        int64_t d = rt_dict_new(8);
        int64_t k = rt_value_int(7);
        int64_t base_reg = live_reg_count();
        int64_t f_scoped = rt_value_float(3.141592653589793);
        check(!core_float_slab_owns((void*)(uintptr_t)(((uint64_t)f_scoped) & ~RT_VALUE_TAG_MASK)),
              "scoped float uses malloc fallback");
        check(rt_num_box_rc_share_fresh(f_scoped) == 1, "malloc float share_fresh == 1");
        check(rt_dict_set(d, k, f_scoped) == 1, "dict set malloc float");
        /* Keep caller ref so f_scoped survives dict teardown at scope end! */
        check(rt_transient_array_scope_end() == 1, "scope end frees scoped dict (locked path!) without deadlock or double-free");
        check(num_rc_len() == 1, "caller ref keeps malloc float alive after scoped dict reclaim");
        check(fabs(rt_value_as_float(f_scoped) - 3.141592653589793) < 1e-12, "malloc float value intact after scope end");
        check(rt_num_box_rc_release(f_scoped) == 1, "caller release frees malloc float");
        check(num_rc_len() == 0, "num_rc_table empty after malloc float release");
        check(live_reg_count() < base_reg, "scoped dict and malloc float both reclaimed");
    }

    /* 4. 100,000+ overwrites of RtCoreWideInt (4e18) and RtCoreUInt (> 2^60) */
    {
        int64_t d = rt_dict_new(8);
        int64_t kw = rt_value_int(1);
        int64_t ku = rt_value_int(2);
        int64_t w0 = rt_value_int_wide(4000000000000000000LL);
        int64_t u0 = rt_value_u64_compact((int64_t)0x9000000000000000ULL);
        check(rt_num_box_rc_share_fresh(w0) == 1, "wide int share_fresh == 1");
        check(rt_num_box_rc_share_fresh(u0) == 1, "wide uint share_fresh == 1");
        rt_dict_set(d, kw, w0);
        rt_dict_set(d, ku, u0);
        rt_num_box_rc_release(w0);
        rt_num_box_rc_release(u0);
        int64_t base_reg = live_reg_count();
        check(num_rc_len() == 2, "2 entries in num_rc_table");

        const int M = 100000;
        for (int i = 0; i < M; i++) {
            int64_t wv = rt_value_int_wide(4000000000000000000LL + (int64_t)i);
            rt_num_box_rc_share_fresh(wv);
            rt_dict_set(d, kw, wv);
            rt_num_box_rc_release(wv);

            int64_t uv = rt_value_u64((int64_t)(0xA000000000000000ULL + (uint64_t)i));
            rt_num_box_rc_share_fresh(uv);
            rt_dict_set(d, ku, uv);
            rt_num_box_rc_release(uv);
        }
        check(live_reg_count() == base_reg, "100k wide int+uint overwrites: live registry delta == 0");
        check(num_rc_len() == 2, "100k wide int+uint overwrites: num_rc_table len == 2");
        check(rt_value_as_int_wide(rt_dict_get(d, kw)) == 4000000000000000000LL + M - 1,
              "wide int final value exact");
        check((uint64_t)rt_value_as_u64(rt_dict_get(d, ku)) == 0xA000000000000000ULL + (uint64_t)(M - 1),
              "wide uint final value exact");
        rt_dict_clear(d);
        check(num_rc_len() == 0, "wide int+uint cleared to 0");
    }

    /* 5. Self-overwrite h[1] = h[1] and aliased reads saved = h[1]; h[1] = next; read(saved) */
    {
        int64_t d = rt_dict_new(8);
        int64_t k = rt_value_int(1);
        int64_t f1 = rt_value_float(42.25);
        rt_num_box_rc_share_fresh(f1);
        rt_dict_set(d, k, f1);
        rt_num_box_rc_release(f1); /* rc == 1, owned only by dict */

        /* Self-overwrite at rc == 1: retain NEW before release OLD keeps rc == 1 */
        int64_t cur = rt_dict_get(d, k);
        rt_dict_set(d, k, cur);
        check(num_rc_len() == 1, "self-overwrite keeps box rooted");
        check(rt_value_as_float(rt_dict_get(d, k)) == 42.25, "self-overwrite value intact");

        /* Aliased read across overwrite */
        int64_t saved = rt_dict_get(d, k);
        check(rt_num_box_rc_retain(saved) == 1, "alias retain succeeds");
        int64_t f2 = rt_value_float(99.75);
        rt_num_box_rc_share_fresh(f2);
        rt_dict_set(d, k, f2);
        rt_num_box_rc_release(f2);
        check(num_rc_len() == 2, "both saved and f2 live");
        check(rt_value_as_float(saved) == 42.25, "aliased saved float intact after overwrite (no UAF)");
        check(rt_value_as_float(rt_dict_get(d, k)) == 99.75, "new dict value exact");
        check(rt_num_box_rc_release(saved) == 1, "release saved frees old float");
        check(num_rc_len() == 1, "only f2 remains after saved release");

        /* Also test self-overwrite on pre-probe 70% load boundary */
        for (int j = 2; j <= 6; j++) {
            rt_dict_set(d, rt_value_int(j), rt_value_int(j));
        }
        int64_t cur2 = rt_dict_get(d, k);
        rt_dict_set(d, k, cur2);
        check(rt_value_as_float(rt_dict_get(d, k)) == 99.75, "70% boundary self-overwrite safe");
        rt_dict_clear(d);
        check(num_rc_len() == 0, "cleared after alias/self-overwrite tests");
    }

    /* 6. rt_core_dict_del with removed != NULL vs removed == NULL, plus boxed key */
    {
        int64_t d = rt_dict_new(8);
        int64_t fk = rt_value_float(1.25);
        int64_t fv = rt_value_float(2.5);
        rt_num_box_rc_share_fresh(fk);
        rt_num_box_rc_share_fresh(fv);
        rt_dict_set(d, fk, fv);
        rt_num_box_rc_release(fk);
        rt_num_box_rc_release(fv);
        check(num_rc_len() == 2, "boxed key and boxed value both tracked");

        /* Delete with removed != NULL (rt_collection_remove): key freed, value returned LIVE! */
        int64_t removed = rt_collection_remove(d, rt_value_float(1.25));
        check(num_rc_len() == 1, "collection_remove freed key, kept removed value live");
        check(rt_value_as_float(removed) == 2.5, "removed value intact (no UAF)");
        check(rt_num_box_rc_release(removed) == 1, "caller releases removed value");
        check(num_rc_len() == 0, "num_rc_table empty after releasing removed value");

        /* Delete with removed == NULL (rt_dict_remove): both key and value freed! */
        int64_t fk2 = rt_value_float(3.5);
        int64_t fv2 = rt_value_int_wide(5000000000000000000LL);
        rt_num_box_rc_share_fresh(fk2);
        rt_num_box_rc_share_fresh(fv2);
        rt_dict_set(d, fk2, fv2);
        rt_num_box_rc_release(fk2);
        rt_num_box_rc_release(fv2);
        check(num_rc_len() == 2, "2 entries before rt_dict_remove");
        check(rt_dict_remove(d, rt_value_float(3.5)) == 1, "rt_dict_remove succeeded");
        check(num_rc_len() == 0, "rt_dict_remove freed both key and value");
    }

    /* 7. rt_dict_copy retains entries; clearing original leaves copy live */
    {
        int64_t d = rt_dict_new(8);
        int64_t f = rt_value_float(123.456);
        rt_num_box_rc_share_fresh(f);
        rt_dict_set(d, rt_value_int(1), f);
        rt_num_box_rc_release(f);
        int64_t copy = rt_dict_copy(d);
        rt_dict_clear(d);
        check(num_rc_len() == 1, "copy retains boxed float after original clear");
        check(rt_value_as_float(rt_dict_get(copy, rt_value_int(1))) == 123.456, "copy value intact");
        rt_dict_clear(copy);
        check(num_rc_len() == 0, "clearing copy frees boxed float");
    }

    /* 8. RC dict free (rt_rc_share + rt_rc_release) with num-RC-rooted values: no deadlock, no double-free */
    {
        int64_t d = rt_dict_new(8);
        int64_t f = rt_value_float(7.75);
        rt_num_box_rc_share_fresh(f);
        rt_dict_set(d, rt_value_int(1), f);
        rt_num_box_rc_release(f);
        check(rt_rc_share(d) == 1, "rt_rc_share on dict with num-rc child");
        check(rt_rc_share(f) == 0, "rt_rc_share refuses already num-rc-rooted float");
        check(rt_rc_share_fresh_value(f) == 0, "rt_rc_share_fresh_value refuses already num-rc-rooted float");
        check(rt_rc_release(d) == 1, "rt_rc_release frees dict and releases num-rc child safely");
        check(num_rc_len() == 0, "num-rc child released by RC dict teardown");
    }

    /* 9. Double-free guards: rt_float_release_fresh & rt_option_release_local refuse num-RC-rooted boxes */
    {
        int64_t f = rt_value_float(8.5);
        rt_num_box_rc_share_fresh(f);
        check(rt_float_release_fresh(f) == 0, "rt_float_release_fresh refuses num-RC-rooted float");
        check(rt_value_as_float(f) == 8.5, "float still live after refused rt_float_release_fresh");
        check(rt_num_box_rc_release(f) == 1, "num_rc_release frees float");
        check(num_rc_len() == 0, "num_rc_table empty after float release");

        int64_t w = rt_value_int_wide(6000000000000000000LL);
        rt_num_box_rc_share_fresh(w);
        /* Construct Some(w) inside a transient scope so rt_enum_new does not
         * intern the enum box; rt_option_release_local frees the enum box and
         * reaches the payload release guard, which MUST refuse num-RC-rooted w. */
        check(rt_transient_array_scope_begin() == 1, "scope begin for option_release_local");
        int64_t opt = rt_option_some(w);
        check(rt_option_release_local(opt) == 1, "rt_option_release_local frees enum box");
        check(rt_transient_array_scope_end() == 1, "scope end after option_release_local");
        check(num_rc_len() == 1, "rt_option_release_local did NOT double-free num-RC-rooted wide int");
        check(rt_value_as_int_wide(w) == 6000000000000000000LL, "wide int payload still live");
        check(rt_num_box_rc_release(w) == 1, "num_rc_release frees wide int");
        check(num_rc_len() == 0, "num_rc_table empty after wide int release");
    }

    /* 10. rt_rc_share_fresh_value for SIMPLE_NATIVE_TEXT_RC=3 supports unrooted Float/Int/UInt leaves */
    {
        int64_t f = rt_value_float(11.5);
        int64_t w = rt_value_int_wide(7000000000000000000LL);
        int64_t u = rt_value_u64((int64_t)0xB000000000000000ULL);
        check(rt_rc_share_fresh_value(f) == 1, "rt_rc_share_fresh_value accepts unrooted float");
        check(rt_rc_share_fresh_value(w) == 1, "rt_rc_share_fresh_value accepts unrooted wide int");
        check(rt_rc_share_fresh_value(u) == 1, "rt_rc_share_fresh_value accepts unrooted wide uint");
        check(rt_num_box_rc_share_fresh(f) == 0, "num_box_rc_share_fresh refuses rc_table-rooted float");
        check(rt_float_release_fresh(f) == 0, "rt_float_release_fresh refuses rc_table-rooted float");
        check(rt_rc_release_value(f) == 1, "rt_rc_release_value frees float leaf");
        check(rt_rc_release_value(w) == 1, "rt_rc_release_value frees wide int leaf");
        check(rt_rc_release_value(u) == 1, "rt_rc_release_value frees wide uint leaf");
    }

    /* 11. P1-1 / P1-2 / P2-2: rt_dict_set_release_fresh_num, rt_dict_remove_release_fresh_num,
     *     rt_boxed_number_release_fresh, and spl_object_entry_forget_v1 on RC-rooted boxes */
    {
        int64_t d = rt_dict_new(8);
        int64_t k = rt_value_int(1);
        int64_t f0 = rt_value_float(10.5);
        check(rt_num_box_rc_share_fresh(f0) == 1, "p11 f0 share_fresh");
        check(rt_dict_set_release_fresh_num(d, k, f0) == 1, "p11 insert via set_release_fresh_num");
        check(rt_num_box_rc_release(f0) == 1, "p11 drop caller ref f0");
        check(num_rc_len() == 1, "p11 dict owns f0");

        /* Repeated overwrite via rt_dict_set_release_fresh_num on RC-rooted boxes
         * must NOT touch replaced_out after RC release (no ABA UAF, no double-free). */
        for (int i = 0; i < 5000; i++) {
            int64_t fn = rt_value_float(20.5 + (double)i);
            rt_num_box_rc_share_fresh(fn);
            check(rt_dict_set_release_fresh_num(d, k, fn) == 1, "p11 overwrite via set_release_fresh_num");
            rt_num_box_rc_release(fn);
        }
        check(num_rc_len() == 1, "p11 exactly 1 RC-rooted float after 5000 set_release_fresh_num overwrites");
        check(rt_boxed_number_release_fresh(rt_dict_get(d, k)) == 0,
              "p11 rt_boxed_number_release_fresh refuses num-RC-rooted float");

        /* P1-2: rt_dict_remove_release_fresh_num on RC-rooted value (key != value) */
        check(rt_dict_remove_release_fresh_num(d, k) == 1, "p12 remove_release_fresh_num (k != v)");
        check(num_rc_len() == 0, "p12 remove_release_fresh_num freed RC-rooted value (no leak)");

        /* P1-2 edge case: key == value (same RC-rooted float as both key and value) */
        int64_t same = rt_value_float(77.25);
        check(rt_num_box_rc_share_fresh(same) == 1, "p12 same share_fresh");
        check(rt_dict_set_release_fresh_num(d, same, same) == 1, "p12 insert key == value");
        check(rt_num_box_rc_release(same) == 1, "p12 drop caller ref (dict holds +2: key + val)");
        check(num_rc_len() == 1, "p12 same live in dict");
        check(rt_dict_remove_release_fresh_num(d, same) == 1, "p12 remove_release_fresh_num (key == value)");
        check(num_rc_len() == 0, "p12 remove_release_fresh_num dropped both key and value counts (no leak)");

        /* P2-2: spl_object_entry_forget_v1 refuses num-RC-rooted heap box */
        int64_t w = rt_value_int_wide(8000000000000000000LL);
        check(rt_num_box_rc_share_fresh(w) == 1, "p22 wide share_fresh");
        void* wp = (void*)(uintptr_t)(((uint64_t)w) & ~RT_VALUE_TAG_MASK);
        check(spl_object_entry_forget_v1(wp, 0) == 0, "p22 spl_object_entry_forget_v1(moves=0) refuses num-RC root");
        check(spl_object_entry_forget_v1(wp, 1) == 0, "p22 spl_object_entry_forget_v1(moves=1) refuses num-RC root");
        check(rt_value_as_int_wide(w) == 8000000000000000000LL, "p22 wide int intact after refused forget");
        check(rt_num_box_rc_release(w) == 1, "p22 release wide int");
        check(num_rc_len() == 0, "p22 num_rc_table empty");
    }

    /* 12. With counted numbers live, a tuple is passed over without the lock, and a
     *     float inside or outside the slab and a wide int are still counted. */
    {
        /* The groups above left stale bits (ASan never reuses an address, so nearly
         * all of them); the table is empty here, so none is needed. */
        check(num_rc_len() == 0, "p13 starts empty");
        memset(core_num_rc_seen, 0, sizeof(core_num_rc_seen));
        int64_t f = rt_value_float(1.5);
        int64_t w = rt_value_int_wide(4100000000000000000LL);
        check(rt_num_box_rc_share_fresh(f) == 1 && rt_num_box_rc_share_fresh(w) == 1, "p13 share_fresh");
        int passed_over = 0;
        for (int i = 0; i < 1000; i++) {
            int64_t t = rt_tuple_new(2);
            if (!core_num_rc_maybe_counted((void*)(uintptr_t)(((uint64_t)t) & ~RT_VALUE_TAG_MASK))) passed_over++;
            check(rt_num_box_rc_retain(t) == 0 && rt_num_box_rc_release(t) == 0, "p13 tuple is not counted");
        }
        check(passed_over > 900, "p13 tuples skip the lock");
        check(rt_num_box_rc_retain(f) == 1 && rt_num_box_rc_retain(w) == 1, "p13 numbers are counted");
        check(rt_num_box_rc_release(f) == 1 && rt_num_box_rc_release(w) == 1, "p13 first release");
        check(num_rc_len() == 2, "p13 both numbers still live");
        check(rt_num_box_rc_release(f) == 1 && rt_num_box_rc_release(w) == 1, "p13 last release");
        check(num_rc_len() == 0, "p13 num_rc_table empty");
    }

    if (failures == 0) {
        puts("PASS: rt_num_box_rc_selfcheck (all 12 groups passed)");
        return 0;
    }
    printf("FAIL: %d failure(s)\n", failures);
    return 1;
}
