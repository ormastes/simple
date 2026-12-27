/*
 * Standalone C unit test for Bug transient_walk_misses_text_pointer_below_64k_2026-12-24.
 *
 * Includes src/runtime/runtime_native.c directly so the exact static helpers
 * (rt_core_text_data_candidate, rt_core_transient_text_data_pointer,
 * rt_core_string_from_data_pointer, core_rc_find_root, rt_core_note_immortal_min_addr)
 * and public functions (rt_string_new, rt_string_len, rt_transient_scope_*) are
 * exercised directly.
 */
#define _GNU_SOURCE
#include "../../../src/runtime/runtime_native.c"

#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static void check_empty_registry_rejects_low_and_high(void) {
    assert(atomic_load_explicit(&rt_core_immortal_min_addr, memory_order_acquire) == 0);
    assert(rt_core_text_data_candidate(0) == NULL);
    assert(rt_core_text_data_candidate(8) == NULL);
    assert(rt_core_text_data_candidate(16) == NULL);
    assert(rt_core_text_data_candidate(0x4000 + (int64_t)offsetof(RtCoreString, data)) == NULL);
    assert(rt_core_text_data_candidate(0x20000 + (int64_t)offsetof(RtCoreString, data)) == NULL);
}

static void check_registered_transient_string_data_ptr(void) {
    rt_transient_array_scope_begin();
    int64_t tagged = rt_string_new((const uint8_t*)"hello\0world", 11);
    RtCoreString* s = rt_core_as_string(tagged);
    assert(s != NULL);
    assert(s->len == 11);

    uintptr_t min_addr = atomic_load_explicit(&rt_core_immortal_min_addr, memory_order_acquire);
    assert(min_addr != 0);
    assert(min_addr <= (uintptr_t)s);

    /* Untagged pointer to RtCoreString.data (rt_interp_cstr layout). */
    int64_t data_word = (int64_t)(uintptr_t)s->data;
    assert(rt_core_text_data_candidate(data_word) == s);

    RtCoreTransientNode node;
    memset(&node, 0, sizeof(node));
    int cls = rt_core_transient_text_data_pointer(data_word, &node);
    assert(cls == 1);
    assert(node.ptr == (void*)s);
    assert(node.kind == RT_CORE_TRANSIENT_STRING);

    assert(rt_core_string_from_data_pointer(data_word) == s);
    /* Embedded NUL preserved through data-pointer lookup (not truncated by strlen). */
    assert(rt_string_len(data_word) == 11);

    /* Small integer words remain rejected in O(1) against min_addr on hosted 64-bit. */
    assert(rt_core_text_data_candidate(0) == NULL);
    assert(rt_core_text_data_candidate(16) == NULL);
    assert(rt_core_text_data_candidate(0x10000) == NULL);
    assert(rt_core_text_data_candidate(0x10000 + (int64_t)offsetof(RtCoreString, data)) == NULL);

    /* Pause scope, promote via untagged data pointer, and confirm transient flag clears. */
    assert(rt_transient_array_scope_pause() == 1);
    assert(rt_transient_heap_promote(data_word) == 1);
    assert(rt_core_transient_text_data_pointer(data_word, &node) == 0);
    assert(rt_core_string_from_data_pointer(data_word) == s);

    rt_transient_array_scope_end();
    /* Promoted string survives scope end. */
    assert(rt_core_string_from_data_pointer(data_word) == s);
    assert(rt_string_len(data_word) == 11);
    assert(memcmp(s->data, "hello\0world", 11) == 0);
}

static void check_low_heap_below_64k_candidate_accepted(void) {
    /* Simulate a freestanding / 32-bit target whose heap starts at 16 KiB (0x4000),
     * well below the former hardcoded 0x10000 + 16 (65552) floor. */
    const uintptr_t low_heap_base = (uintptr_t)0x4000u;
    const uint64_t data_off = offsetof(RtCoreString, data);
    rt_core_note_immortal_min_addr(low_heap_base);

    assert(atomic_load_explicit(&rt_core_immortal_min_addr, memory_order_acquire) == low_heap_base);

    /* Candidate at 0x4000 + data_off must NOT be discarded as a small integer. */
    int64_t low_data_word = (int64_t)(low_heap_base + data_off);
    assert(rt_core_text_data_candidate(low_data_word) == (RtCoreString*)low_heap_base);

    /* Candidate at 0x8000 + data_off (still < 64 KiB) must also be accepted. */
    int64_t mid_low_word = (int64_t)(0x8000u + data_off);
    assert(rt_core_text_data_candidate(mid_low_word) == (RtCoreString*)(uintptr_t)0x8000u);

    /* Addresses below low_heap_base, below data_off, or misaligned must still be rejected. */
    assert(rt_core_text_data_candidate((int64_t)(low_heap_base - 8 + data_off)) == NULL);
    assert(rt_core_text_data_candidate(0) == NULL);
    assert(rt_core_text_data_candidate((int64_t)(data_off - 8)) == NULL);
    assert(rt_core_text_data_candidate(low_data_word | 1) == NULL);
    assert(rt_core_text_data_candidate(low_data_word | 4) == NULL);

    /* Unregistered low candidate must be rejected by registry membership BEFORE any
     * dereference of 0x4000 (proves no crash on unmapped address). */
    RtCoreTransientNode node;
    assert(rt_core_transient_text_data_pointer(low_data_word, &node) == -1);
    assert(rt_core_string_from_data_pointer(low_data_word) == NULL);
    assert(rt_string_len(low_data_word) == -1);
}

int main(void) {
    check_empty_registry_rejects_low_and_high();
    check_registered_transient_string_data_ptr();
    check_low_heap_below_64k_candidate_accepted();
    printf("PASS transient_low_addr_text_test\n");
    return 0;
}
