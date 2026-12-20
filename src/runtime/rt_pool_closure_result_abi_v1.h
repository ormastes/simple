#ifndef SIMPLE_RT_POOL_CLOSURE_RESULT_ABI_V1_H
#define SIMPLE_RT_POOL_CLOSURE_RESULT_ABI_V1_H

/* A legacy core has no metadata and its registered entries return tagged
 * values. Only the verified ELF route exports a capability for new producers.
 * A producer opting in references this pool symbol AND the new core constructor. */
#if defined(__ELF__) && (defined(__clang__) || defined(__GNUC__))
extern int64_t rt_closure_returns_native_i64_0_v1(int64_t) __attribute__((weak));

static int spl_pool_closure_returns_native_i64(int64_t closure) {
    return rt_closure_returns_native_i64_0_v1 && rt_closure_returns_native_i64_0_v1(closure);
}

int64_t rt_pool_native_i64_0_abi_v1(void) { return 1; }
#else
static int spl_pool_closure_returns_native_i64(int64_t closure) { (void)closure; return 0; }
#endif
#endif
