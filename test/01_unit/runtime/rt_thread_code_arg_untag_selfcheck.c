#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include "runtime_thread.c"

typedef struct {
    uint8_t kind;
    uint8_t reserved[3];
    uint32_t transient_scope_id;
    int64_t func_ptr;
    int64_t capture_count;
    int64_t captures[1];
} TestClosure;

int64_t rt_value_int(int64_t v) { return v << 3; }
int64_t rt_value_unbox_int(int64_t v) { return ((uint64_t)v & 7u) == 0 ? v >> 3 : v; } /* no wide boxes here */
int64_t rt_cstring_to_text(const char* s) { (void)s; return 0; }

static TestClosure registered;

static TestClosure* test_closure(int64_t value) {
    if (((uint64_t)value & TAG_MASK) != TAG_HEAP) return NULL;
    TestClosure* c = (TestClosure*)(uintptr_t)((uint64_t)value & ~(uint64_t)TAG_MASK);
    return c == &registered ? c : NULL;
}

int64_t rt_closure_func_ptr(int64_t closure) {
    TestClosure* c = test_closure(closure);
    return c ? c->func_ptr : 0;
}

int64_t rt_closure_retain(int64_t closure) {
    return test_closure(closure) ? 1 : 0;
}

int64_t rt_closure_release(int64_t closure) {
    return test_closure(closure) ? 1 : 0;
}

static int64_t lcg_worker_i64(int64_t seed, int64_t iters) {
    int64_t s = seed + 1;
    for (int64_t i = 0; i < iters; i++) {
        s = (s * 48271LL) % 2147483647LL;
    }
    return s;
}

static int64_t boxed_closure_worker(int64_t closure, int64_t a_tagged, int64_t b_tagged) {
    TestClosure* c = test_closure(closure);
    if (!c) return -1;
    assert(((uint64_t)a_tagged & TAG_MASK) == TAG_INT);
    assert(((uint64_t)b_tagged & TAG_MASK) == TAG_INT);
    return ((a_tagged >> 3) + (b_tagged >> 3) + c->captures[0]) << 3;
}

int main(void) {
    /* 1. rt_native_worker_arg untags TAG_INT iff raw_worker_args == 1 */
    assert(rt_native_worker_arg(100LL << 3, 1) == 100LL);
    assert(rt_native_worker_arg(500000LL << 3, 1) == 500000LL);
    assert(rt_native_worker_arg((int64_t)((uint64_t)(-7LL) << 3), 1) == -7LL);
    assert(rt_native_worker_arg(3LL, 1) == 3LL); /* TAG_SPECIAL nil stays untouched */
    assert(rt_native_worker_arg(0x123401LL, 1) == 0x123401LL); /* TAG_HEAP stays untouched */
    assert(rt_native_worker_arg(100LL << 3, 0) == (100LL << 3));

    /* 2. Bare code address via RT_WORKER_CLOSURE_VALUE receives untagged i64 args */
    int64_t handles[4];
    for (int i = 0; i < 4; i++) {
        handles[i] = rt_thread_spawn_isolated_with_args(
            (int64_t)(intptr_t)lcg_worker_i64,
            (int64_t)(100 + i) << 3,
            500000LL << 3);
        assert(handles[i] != 0);
    }
    int64_t par_sum = 0;
    for (int i = 0; i < 4; i++) {
        par_sum += rt_thread_join(handles[i]);
        rt_thread_free(handles[i]);
    }
    assert(par_sum == 4168202685LL);

    /* 3. TAG_HEAP boxed closure still keeps *raw == 0 (tagged RuntimeValue args) */
    registered.kind = 0;
    registered.transient_scope_id = 0;
    registered.func_ptr = (int64_t)(intptr_t)boxed_closure_worker;
    registered.capture_count = 1;
    registered.captures[0] = 37;
    int64_t closure_val = (int64_t)((uintptr_t)&registered | (uintptr_t)TAG_HEAP);
    int64_t hc = rt_thread_spawn_isolated_with_args(closure_val, 2LL << 3, 3LL << 3);
    assert(hc != 0);
    assert((rt_thread_join(hc) >> 3) == 42);
    rt_thread_free(hc);

    printf("PASS rt_thread_code_arg_untag_selfcheck par_sum=%lld\n", (long long)par_sum);
    return 0;
}
