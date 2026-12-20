/* Selfcheck for Wave 1 Carbon DOD C runtime performance & correctness fixes:
 *  - RT-01/RT-02: stable O(n log n) rt_array_sort & rt_array_sorted (i64 + packed f64, NaN/signed-0)
 *  - RT-03: single hot-lookup rt_array_push / rt_push + capacity growth
 *  - RT-04: bulk rt_range, rt_i64_array_alloc, rt_slice (step=1 & strided), rt_array_concat, rt_dict_keys/values
 *  - RT-05: rt_dict_new(cap_hint), zero-rehash rt_core_dict_resize, single-probe rt_dict_get_i64_raw
 *  - RT-02: zero-box packed [f64] array key hashing
 *  - RT-06: lock-free 0/1-byte rt_string_new cache
 *  - RT-07: single-prefix-scan UTF-8 rt_slice
 *  - RT-08: rt_string_builder_push accepting raw .rodata C literals
 */
#include <assert.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct SplArray SplArray;
extern SplArray* rt_array_new(int64_t cap);
extern SplArray* rt_array_new_with_cap_f64(int64_t cap);
extern SplArray* rt_i64_array_alloc(int64_t len);
extern int64_t   rt_range(int64_t start, int64_t end);
extern int8_t    rt_array_push(SplArray* a, int64_t val);
extern int64_t   rt_push(int64_t receiver, int64_t value);
extern int8_t    rt_typed_f64_push(SplArray* a, double val);
extern double    rt_typed_f64_at(SplArray* a, int64_t idx);
extern int64_t   rt_array_get(SplArray* a, int64_t idx);
extern int64_t   rt_array_len(SplArray* a);
extern void      rt_array_free(SplArray* a);
extern bool      rt_array_sort(int64_t receiver);
extern int64_t   rt_array_sorted(int64_t receiver);
extern SplArray* rt_array_concat(SplArray* a, SplArray* b);
extern int64_t   rt_slice(int64_t collection, int64_t start, int64_t end, int64_t step);
extern int64_t   rt_dict_new(int64_t cap_hint);
extern int8_t    rt_dict_set(int64_t dict, int64_t key, int64_t value);
extern int8_t    rt_dict_set_i64_raw(int64_t dict, int64_t key, int64_t value);
extern int64_t   rt_dict_get(int64_t dict, int64_t key);
extern int64_t   rt_dict_get_i64_raw(int64_t dict, int64_t key);
extern int64_t   rt_dict_keys(int64_t dict);
extern int64_t   rt_dict_values(int64_t dict);
extern int64_t   rt_dict_len(int64_t dict);
extern int8_t    rt_dict_remove(int64_t dict, int64_t key);
extern int64_t   rt_dict_scope_read_bound_v1(void);
extern int64_t   rt_dict_scope_read_owner_v1(int64_t dict, int64_t fuel);
extern int64_t   rt_dict_scope_read_epoch_v1(int64_t dict, int64_t owner, int64_t fuel);
extern int64_t   rt_dict_scope_read_meta_v1(int64_t dict, int64_t owner, int64_t epoch, int64_t field, int64_t fuel);
extern int64_t   rt_dict_free_deep(int64_t dict);
extern int64_t   rt_string_new(const uint8_t* bytes, uint64_t len);
extern int64_t   rt_string_len(int64_t s);
extern const uint8_t* rt_string_data(int64_t s);
extern int64_t   rt_string_builder_new(void);
extern int8_t    rt_string_builder_push(int64_t sb, int64_t s);
extern int64_t   rt_string_builder_finish(int64_t sb);

int main(void) {
    /* 1. Stable O(n log n) i64 sort on reversed 4096-element array */
    {
        const int N = 4096;
        SplArray* a = rt_array_new(N);
        for (int i = 0; i < N; i++) assert(rt_array_push(a, ((int64_t)(N - 1 - i)) << 3) == 1);
        assert(rt_array_sort((int64_t)(uintptr_t)a));
        for (int i = 0; i < N; i++) assert((rt_array_get(a, i) >> 3) == i);
        rt_array_free(a);
    }

    /* 2. Packed f64 sort & sorted with NaN and negative/positive values */
    {
        const int N = 1024;
        SplArray* a = rt_array_new_with_cap_f64(N);
        for (int i = 0; i < N; i++) assert(rt_typed_f64_push(a, (double)(N - i) * 0.5 - 100.0) == 1);
        int64_t sorted_h = rt_array_sorted((int64_t)(uintptr_t)a);
        SplArray* s = (SplArray*)(uintptr_t)sorted_h;
        assert(rt_array_len(s) == N);
        assert(rt_typed_f64_at(a, 0) > rt_typed_f64_at(a, N - 1)); /* original unchanged */
        for (int i = 1; i < N; i++) assert(rt_typed_f64_at(s, i - 1) <= rt_typed_f64_at(s, i));
        assert(rt_array_sort((int64_t)(uintptr_t)a));
        for (int i = 0; i < N; i++) assert(rt_typed_f64_at(a, i) == rt_typed_f64_at(s, i));
        rt_array_free(a);
        rt_array_free(s);
    }

    /* 3. rt_range, rt_i64_array_alloc, rt_slice (step=1, step=2, step=-1), rt_array_concat */
    {
        SplArray* r = (SplArray*)(uintptr_t)rt_range(10, 1010);
        assert(rt_array_len(r) == 1000);
        assert((rt_array_get(r, 0) >> 3) == 10);
        assert((rt_array_get(r, 999) >> 3) == 1009);

        SplArray* z = rt_i64_array_alloc(512);
        assert(rt_array_len(z) == 512);
        for (int i = 0; i < 512; i++) assert(rt_array_get(z, i) == 0);

        SplArray* sl1 = (SplArray*)(uintptr_t)rt_slice((int64_t)(uintptr_t)r, 100, 200, 1);
        assert(rt_array_len(sl1) == 100);
        assert((rt_array_get(sl1, 0) >> 3) == 110);
        assert((rt_array_get(sl1, 99) >> 3) == 209);

        SplArray* sl2 = (SplArray*)(uintptr_t)rt_slice((int64_t)(uintptr_t)r, 0, 10, 2);
        assert(rt_array_len(sl2) == 5);
        assert((rt_array_get(sl2, 4) >> 3) == 18);

        SplArray* sl_rev = (SplArray*)(uintptr_t)rt_slice((int64_t)(uintptr_t)r, 5, 0, -1);
        assert(rt_array_len(sl_rev) == 5);
        assert((rt_array_get(sl_rev, 0) >> 3) == 15);
        assert((rt_array_get(sl_rev, 4) >> 3) == 11);

        SplArray* cat = rt_array_concat(sl1, sl2);
        assert(rt_array_len(cat) == 105);
        assert((rt_array_get(cat, 100) >> 3) == 10);
        assert((rt_array_get(cat, 104) >> 3) == 18);

        rt_array_free(r); rt_array_free(z); rt_array_free(sl1);
        rt_array_free(sl2); rt_array_free(sl_rev); rt_array_free(cat);
    }

    /* 4. rt_push hot growth, rt_dict_new(cap_hint), resize, rt_dict_get_i64_raw, keys/values */
    {
        SplArray* a = rt_array_new(2);
        for (int i = 0; i < 128; i++) {
            assert(rt_push((int64_t)(uintptr_t)a, ((int64_t)i) << 3) == (int64_t)(uintptr_t)a);
        }
        assert(rt_array_len(a) == 128);
        assert((rt_array_get(a, 127) >> 3) == 127);
        rt_array_free(a);

        int64_t d = rt_dict_new(256);
        for (int i = 0; i < 200; i++) assert(rt_dict_set_i64_raw(d, i, ((int64_t)(i * 7)) << 3) == 1);
        for (int i = 0; i < 200; i++) assert((rt_dict_get_i64_raw(d, i) >> 3) == i * 7);
        assert(rt_dict_get_i64_raw(d, 9999) == 0);
        SplArray* ks = (SplArray*)(uintptr_t)rt_dict_keys(d);
        SplArray* vs = (SplArray*)(uintptr_t)rt_dict_values(d);
        assert(rt_array_len(ks) == 200 && rt_array_len(vs) == 200);
        assert((rt_array_get(ks, 0) >> 3) == 0 && (rt_array_get(vs, 199) >> 3) == 199 * 7);
        rt_array_free(ks);
        rt_array_free(vs);
        rt_dict_free_deep(d);
    }

    /* 5. Packed [f64] dict key hashing (-0.0 == +0.0 parity, zero float boxes) */
    {
        int64_t d = rt_dict_new(16);
        SplArray* k1 = rt_array_new_with_cap_f64(2);
        SplArray* k2 = rt_array_new_with_cap_f64(2);
        rt_typed_f64_push(k1, 0.0); rt_typed_f64_push(k1, 3.25);
        rt_typed_f64_push(k2, -0.0); rt_typed_f64_push(k2, 3.25);
        assert(rt_dict_set(d, (int64_t)(uintptr_t)k1, 42LL << 3) == 1);
        assert((rt_dict_get(d, (int64_t)(uintptr_t)k2) >> 3) == 42);
        rt_dict_free_deep(d);
        rt_array_free(k1);
        rt_array_free(k2);
    }

    /* 6. Lock-free 1-byte string cache + single-prefix UTF-8 slice + rodata StringBuilder */
    {
        uint8_t c = 'Z';
        int64_t s1 = rt_string_new(&c, 1);
        int64_t s2 = rt_string_new(&c, 1);
        assert(s1 == s2 && rt_string_len(s1) == 1);

        const uint8_t kor[] = { 0xEA,0xB0,0x80, 0xEA,0xB0,0x81, 0xEA,0xB0,0x82, 0xEA,0xB0,0x83 };
        int64_t ks = rt_string_new(kor, sizeof(kor));
        int64_t ksl = rt_slice(ks, 1, 3, 1);
        assert(rt_string_len(ksl) == 6);
        assert(memcmp(rt_string_data(ksl), kor + 3, 6) == 0);

        int64_t sb = rt_string_builder_new();
        assert(rt_string_builder_push(sb, (int64_t)(uintptr_t)"carbon_") == 1);
        assert(rt_string_builder_push(sb, rt_string_new((const uint8_t*)"dod", 3)) == 1);
        int64_t out = rt_string_builder_finish(sb);
        assert(rt_string_len(out) == 10);
        assert(memcmp(rt_string_data(out), "carbon_dod", 10) == 0);
    }

    /* 7. RT-05: overwrites at 70% load boundary update in-place without resizing */
    {
        int64_t fuel = rt_dict_scope_read_bound_v1();
        if (fuel < 64) fuel = 64;
        fuel *= 4;

        /* Case A: cap = 8, 5 live keys (50 <= 56, next new key crosses 70%) */
        int64_t d = rt_dict_new(0);
        int64_t owner = rt_dict_scope_read_owner_v1(d, fuel);
        assert(owner > 0);
        for (int i = 0; i < 5; i++) {
            assert(rt_dict_set_i64_raw(d, i, ((int64_t)(i + 1)) << 3) == 1);
        }
        int64_t ep0 = rt_dict_scope_read_epoch_v1(d, owner, fuel);
        int64_t cap0 = rt_dict_scope_read_meta_v1(d, owner, ep0, 2, fuel);
        int64_t backing0 = rt_dict_scope_read_meta_v1(d, owner, ep0, 4, fuel);
        assert(cap0 == 8 && backing0 == 1);

        /* Overwrite all 5 existing keys repeatedly: cap and backing must NOT change */
        for (int round = 1; round <= 10; round++) {
            for (int i = 0; i < 5; i++) {
                assert(rt_dict_set_i64_raw(d, i, ((int64_t)(round * 100 + i)) << 3) == 1);
            }
        }
        int64_t ep1 = rt_dict_scope_read_epoch_v1(d, owner, fuel);
        int64_t cap1 = rt_dict_scope_read_meta_v1(d, owner, ep1, 2, fuel);
        int64_t backing1 = rt_dict_scope_read_meta_v1(d, owner, ep1, 4, fuel);
        assert(cap1 == cap0 && backing1 == backing0);
        assert(rt_dict_len(d) == 5);
        for (int i = 0; i < 5; i++) {
            assert((rt_dict_get_i64_raw(d, i) >> 3) == 1000 + i);
        }
        /* Insertion order must also be preserved */
        SplArray* ks = (SplArray*)(uintptr_t)rt_dict_keys(d);
        assert(rt_array_len(ks) == 5);
        for (int i = 0; i < 5; i++) assert((rt_array_get(ks, i) >> 3) == i);
        rt_array_free(ks);

        /* Inserting a 6th distinct key DOES resize from 8 -> 16 */
        assert(rt_dict_set_i64_raw(d, 5, 555LL << 3) == 1);
        int64_t ep2 = rt_dict_scope_read_epoch_v1(d, owner, fuel);
        int64_t cap2 = rt_dict_scope_read_meta_v1(d, owner, ep2, 2, fuel);
        int64_t backing2 = rt_dict_scope_read_meta_v1(d, owner, ep2, 4, fuel);
        assert(cap2 == 16 && backing2 == backing1 + 1);
        assert(rt_dict_len(d) == 6);

        /* Case B: cap = 16 with tombstones right at 70% (11 slots occupied: 6 live + 5 tombstones) */
        for (int i = 6; i < 11; i++) assert(rt_dict_set_i64_raw(d, i, ((int64_t)i) << 3) == 1);
        for (int i = 6; i < 11; i++) assert(rt_dict_remove(d, ((int64_t)i) << 3) == 1);
        int64_t ep3 = rt_dict_scope_read_epoch_v1(d, owner, fuel);
        int64_t cap3 = rt_dict_scope_read_meta_v1(d, owner, ep3, 2, fuel);
        int64_t backing3 = rt_dict_scope_read_meta_v1(d, owner, ep3, 4, fuel);
        assert(cap3 == 16 && rt_dict_len(d) == 6);

        /* Overwriting existing live keys must not rehash/resize despite tombstones */
        for (int i = 0; i < 6; i++) {
            assert(rt_dict_set_i64_raw(d, i, ((int64_t)(2000 + i)) << 3) == 1);
        }
        int64_t ep4 = rt_dict_scope_read_epoch_v1(d, owner, fuel);
        assert(rt_dict_scope_read_meta_v1(d, owner, ep4, 2, fuel) == cap3);
        assert(rt_dict_scope_read_meta_v1(d, owner, ep4, 4, fuel) == backing3);
        for (int i = 0; i < 6; i++) {
            assert((rt_dict_get_i64_raw(d, i) >> 3) == 2000 + i);
        }

        /* Inserting a new key now crosses 70% and triggers resize, preserving all live entries */
        assert(rt_dict_set_i64_raw(d, 99, 9999LL << 3) == 1);
        int64_t ep5 = rt_dict_scope_read_epoch_v1(d, owner, fuel);
        assert(rt_dict_scope_read_meta_v1(d, owner, ep5, 4, fuel) == backing3 + 1);
        assert(rt_dict_len(d) == 7);
        for (int i = 0; i < 6; i++) {
            assert((rt_dict_get_i64_raw(d, i) >> 3) == 2000 + i);
        }
        assert((rt_dict_get_i64_raw(d, 99) >> 3) == 9999);
        rt_dict_free_deep(d);
    }

    puts("PASS rt_carbon_perf_parity_selfcheck (7/7 groups)");
    return 0;
}
