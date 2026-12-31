/* cost <mode> <n>: runtime cost of typed structs and of the boxed-number counters. RT = path of runtime_native.c */
#include RT
#include <stdio.h>
#ifndef RT_BASIC_STRUCT_HEADER /* rc.87: a plain type number */
#define RT_BASIC_STRUCT_HEADER 0
#endif
#ifndef HAVE_NUM
#define HAVE_NUM 1
#endif
int main(int argc, char** argv) {
    const char* m = argv[1]; long n = atol(argv[2]); (void)argc;
    const int64_t type = (int64_t)(RT_BASIC_STRUCT_HEADER | 5);
    volatile int64_t sink = 0;
    if (!strcmp(m, "raw_pair")) for (long i = 0; i < n; i++) { void* p = rt_alloc(40); rt_free(p); }
    else if (!strcmp(m, "typed_pair")) for (long i = 0; i < n; i++) { void* p = rt_struct_alloc_typed(40, type); rt_free(p); }
    else if (!strcmp(m, "raw_live") || !strcmp(m, "typed_live")) {
        void** ps = malloc((size_t)(n + 1) * sizeof *ps);
        int typed = m[0] == 't';
        for (long i = 0; i < n; i++) ps[i] = typed ? rt_struct_alloc_typed(40, type) : rt_alloc(40);
        for (long i = 0; i < n; i++) rt_free(ps[i]);
        free(ps);
    }
#if HAVE_NUM
    else {
        int64_t v = 0;
        if (!strncmp(m, "num_int", 7)) v = rt_value_int(42);
        else if (!strncmp(m, "num_struct", 10)) v = (int64_t)(uintptr_t)rt_struct_alloc_typed(40, type);
        else v = rt_string_new((const uint8_t*)"hello", 5);
        if (strstr(m, "_boxes")) sink += rt_num_box_rc_share_fresh(rt_value_float(1.0 / 3.0));
#ifdef INLINE_TEST /* what the generated helper would do */
#define R(f, x) ((((uint64_t)(x)) & 7) == 1 ? f(x) : 0)
#else
#define R(f, x) f(x)
#endif
        for (long i = 0; i < n; i++) {
            __asm__ volatile("" : "+r"(v));
            (void)R(rt_num_box_rc_retain, v);
            __asm__ volatile("" : "+r"(v));
            (void)R(rt_num_box_rc_release, v);
        }
    }
#endif
    return (int)(sink & 0);
}
