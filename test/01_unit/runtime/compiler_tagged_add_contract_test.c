/* Link against the real core-C runtime, not a mocked tag implementation.
 * Negative modes must terminate through the runtime's error convention. */
#include <stdint.h>
#include <string.h>
#include "runtime.h"

int main(int argc, char** argv) {
    if (argc > 1) {
        if (strcmp(argv[1], "nil") == 0)
            (void)rt_tagged_add(rt_value_nil(), rt_value_int(1));
        else if (strcmp(argv[1], "bool") == 0)
            (void)rt_tagged_add(rt_value_bool(1), rt_value_int(1));
        else if (strcmp(argv[1], "unregistered") == 0)
            /* runtime_native.c: TAG_INT=0, TAG_HEAP=1; 4096 is aligned. */
            (void)rt_tagged_add(INT64_C(4096) | INT64_C(1), rt_value_int(1));
        else return 30;
        return 31; /* A negative mode returning is a failed rejection. */
    }
    if (rt_value_as_int_wide(rt_tagged_add(rt_value_int(5), rt_value_int(3))) != 8) return 1;
    if (rt_value_as_float(rt_tagged_add(rt_value_float(2.5), rt_value_float(0.5))) != 3.0) return 2;
    if (rt_value_as_float(rt_tagged_add(rt_value_float(2.5), rt_value_int(3))) != 5.5) return 3;
    if (rt_value_as_int_wide(rt_tagged_add(rt_value_int(INT64_C(1152921504606846975)), rt_value_int(1))) != INT64_C(1152921504606846976)) return 4;
    if (rt_value_as_int_wide(rt_tagged_add(rt_value_int(INT64_MAX), rt_value_int(1))) != INT64_MIN) return 5;
    if (rt_value_as_int_wide(rt_tagged_add(rt_value_int(INT64_MIN), rt_value_int(-1))) != INT64_MAX) return 6;
    if (rt_any_add(5, 3) != 8) return 7; /* Existing raw ABI stays intact. */
    int64_t prefix = rt_string_new((const uint8_t*)"n=", 2);
    if (strcmp(rt_interp_cstr(rt_tagged_add(prefix, rt_value_int(INT64_C(1152921504606846976)))), "n=1152921504606846976") != 0) return 8;
    if (strcmp(rt_interp_cstr(rt_tagged_add(prefix, rt_value_u64(-1))), "n=18446744073709551615") != 0) return 9;
    /* Existing text+nil coercion renders nil as the empty string. */
    if (strcmp(rt_interp_cstr(rt_tagged_add(prefix, rt_value_nil())), "n=") != 0) return 10;
    /* Unsigned u64 dynamic addition (native_list_u64_above_i63_read_as_signed_2026-12-24). */
    int64_t big_u = rt_value_u64((int64_t)UINT64_C(9223372036854775818));
    int64_t add_u1 = rt_tagged_add(big_u, rt_value_int(1));
    if (!rt_value_is_uint(add_u1) || (uint64_t)rt_value_as_u64(add_u1) != UINT64_C(9223372036854775819)) return 11;
    int64_t add_wrap = rt_tagged_add(rt_value_u64(-1), rt_value_int(1));
    if (!rt_value_is_uint(add_wrap) || (uint64_t)rt_value_as_u64(add_wrap) != 0) return 12;
    if (rt_value_as_float(rt_tagged_add(rt_value_u64(8), rt_value_float(0.5))) != 8.5) return 13;
    int64_t any_u1 = rt_any_add(big_u, rt_value_int(1));
    if (!rt_value_is_uint(any_u1) || (uint64_t)rt_value_as_u64(any_u1) != UINT64_C(9223372036854775819)) return 14;
    if (rt_value_as_float(rt_any_add(rt_value_u64(8), rt_value_float(0.5))) != 8.5) return 15;
    return 0;
}
