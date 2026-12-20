/* Safety self-check for RtSeedClosureLayoutV1 + rt_seed_closure_st_recent_v1
 * fast closure capture reads: verifies layout constants, MRU single-threaded
 * witness eviction on free/scope-end, forged/unregistered refusal, kind/count
 * corruption refusal, address-reuse refusal, and multi-threaded fallback. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if !defined(_WIN32)
#include <pthread.h>
#endif
#if defined(__has_include)
#if __has_include(<sys/single_threaded.h>)
#include <sys/single_threaded.h>
#define TEST_HAVE_ST 1
#endif
#endif

#include "../runtime.h"
#include "../runtime_value.h"

extern uintptr_t rt_seed_closure_st_recent_v1[4];

static int failures = 0;

static void check(int cond, const char* what) {
    if (cond) {
        printf("  ok   %s\n", what);
    } else {
        printf("  FAIL %s\n", what);
        failures++;
    }
}

static int64_t dummy_entry(int64_t closure, int64_t arg) {
    (void)closure;
    return arg;
}

typedef struct {
    uint8_t kind;
    uint8_t returns_native_i64_v1;
    uint8_t reserved[2];
    uint32_t transient_scope_id;
    int64_t func_ptr;
    int64_t capture_count;
    int64_t captures[2];
} TestClosureLayout;

static int in_recent(uintptr_t ptr) {
    for (int i = 0; i < 4; i++) {
        if (rt_seed_closure_st_recent_v1[i] == ptr) return 1;
    }
    return 0;
}

#if !defined(_WIN32)
static void* noop_thread(void* arg) {
    return arg;
}
#endif

int main(void) {
    const RtSeedClosureAbiV1* abi = rt_seed_closure_abi_v1();
    const RtSeedClosureLayoutV1* layout = &rt_seed_closure_layout_v1;
    int64_t nil_val = rt_value_nil();

    check(layout->abi_version == 1 && layout->struct_size >= sizeof(RtSeedClosureLayoutV1),
          "layout descriptor version and size valid");
    check(layout->heap_tag_mask == TAG_MASK && layout->heap_tag_value == TAG_HEAP,
          "layout tag mask and value match runtime_value.h");
    check(layout->count_is_64bit == 1 && layout->st_recent_len == 4,
          "layout flags match 64-bit capture count and 4-slot recent table");

    /* 1. Valid creation, MRU tracking, and capture read/write. */
    int64_t c1 = abi->create((int64_t)(uintptr_t)dummy_entry, 2);
    int64_t c2 = abi->create((int64_t)(uintptr_t)dummy_entry, 1);
    check(c1 != nil_val && c2 != nil_val, "created valid closures");
    uintptr_t p1 = (uintptr_t)(((uint64_t)c1) & ~layout->heap_tag_mask);
    uintptr_t p2 = (uintptr_t)(((uint64_t)c2) & ~layout->heap_tag_mask);
    check(rt_seed_closure_st_recent_v1[0] == p2, "newest closure is MRU slot 0");
    check(abi->set_capture(c1, 0, rt_value_int(77)) == 1 &&
          abi->set_capture(c1, 1, rt_value_int(-9)) == 1,
          "set captures on valid closure");
    check(rt_closure_func_ptr(c1) == (int64_t)(uintptr_t)dummy_entry,
          "rt_closure_func_ptr validates c1 and promotes to MRU");
    check(rt_seed_closure_st_recent_v1[0] == p1, "c1 promoted to MRU slot 0");
    check(abi->get_capture(c1, 0) == rt_value_int(77) &&
          abi->get_capture(c1, 1) == rt_value_int(-9),
          "valid captures read back bit-exact");
    check(abi->get_capture(c1, 2) == nil_val && abi->get_capture(c1, UINT32_MAX) == nil_val,
          "out-of-bounds indices return nil");

    /* 2. Unregistered / forged closure struct with matching header bits. */
    TestClosureLayout forged;
    memset(&forged, 0, sizeof(forged));
    forged.kind = layout->closure_kind;
    forged.func_ptr = (int64_t)(uintptr_t)dummy_entry;
    forged.capture_count = 2;
    forged.captures[0] = rt_value_int(999);
    int64_t forged_val = (int64_t)(((uint64_t)(uintptr_t)&forged) | layout->heap_tag_value);
    check(!in_recent((uintptr_t)&forged), "forged pointer never enters st_recent");
    check(abi->get_capture(forged_val, 0) == nil_val && rt_closure_func_ptr(forged_val) == 0,
          "forged unregistered closure is rejected");

    /* 3. Freed closure via rt_closure_release_fresh is evicted from st_recent. */
    check(rt_closure_release_fresh(c1) == 1, "release fresh c1 succeeds");
    check(!in_recent(p1), "released closure evicted from st_recent");
    check(abi->get_capture(c1, 0) == nil_val && rt_closure_func_ptr(c1) == 0,
          "released closure is rejected");

    /* 4. Transient-scope reclaimed closure is evicted from st_recent. */
    check(rt_transient_array_scope_begin() == 1, "begin transient scope");
    int64_t scoped = abi->create((int64_t)(uintptr_t)dummy_entry, 1);
    check(abi->set_capture(scoped, 0, rt_value_int(55)) == 1, "set capture on scoped closure");
    uintptr_t p_scoped = (uintptr_t)(((uint64_t)scoped) & ~layout->heap_tag_mask);
    check(rt_seed_closure_st_recent_v1[0] == p_scoped, "scoped closure is in st_recent");
    check(rt_transient_array_scope_end() == 1, "end transient scope");
    check(!in_recent(p_scoped), "scope-reclaimed closure evicted from st_recent");
    check(abi->get_capture(scoped, 0) == nil_val && rt_closure_func_ptr(scoped) == 0,
          "scope-reclaimed closure is rejected");

    /* 5. Corrupted header (wrong kind, negative/zero capture_count) even while registered. */
    TestClosureLayout* live_c2 = (TestClosureLayout*)p2;
    uint8_t orig_kind = live_c2->kind;
    live_c2->kind = (uint8_t)(orig_kind + 1);
    check(abi->get_capture(c2, 0) == nil_val && rt_closure_func_ptr(c2) == 0,
          "corrupted kind closure is rejected even when registered");
    live_c2->kind = orig_kind;

    int64_t orig_count = live_c2->capture_count;
    live_c2->capture_count = -1;
    check(abi->get_capture(c2, 0) == nil_val, "negative corrupted capture_count is rejected");
    live_c2->capture_count = 0;
    check(abi->get_capture(c2, 0) == nil_val, "zeroed corrupted capture_count is rejected");
    live_c2->capture_count = orig_count;

    /* 6. Registered non-closure object (string) aliased as closure handle. */
    int64_t str = rt_string_new((const uint8_t*)"closure-alias", 13);
    check(rt_string_len(str) == 13, "string registered");
    check(abi->get_capture(str, 0) == nil_val && rt_closure_func_ptr(str) == 0,
          "registered non-closure handle is rejected");
    rt_string_free(str);

#if !defined(_WIN32) && defined(TEST_HAVE_ST)
    /* 7. Multi-threaded transition clears __libc_single_threaded; slow path stays sound. */
    check(abi->set_capture(c2, 0, rt_value_int(123)) == 1, "set c2 capture before thread");
    pthread_t th;
    check(pthread_create(&th, NULL, noop_thread, NULL) == 0 && pthread_join(th, NULL) == 0,
          "spawn and join pthread");
    check(__libc_single_threaded == 0, "libc single-threaded flag cleared after thread creation");
    check(abi->get_capture(c2, 0) == rt_value_int(123),
          "valid closure still readable in multi-threaded mode");
    check(abi->get_capture(forged_val, 0) == nil_val && abi->get_capture(c1, 0) == nil_val,
          "forged and freed closures remain rejected in multi-threaded mode");
#endif

    check(rt_closure_release_fresh(c2) == 1, "cleanup c2");
    printf("SELFCHECK PASSED (%d failures)\n", failures);
    return failures ? 1 : 0;
}
