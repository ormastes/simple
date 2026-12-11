/* Selfcheck for rt_option_float_tagged, the Option::Some float equality bridge
 * in rt_native_eq, and rt_trap_negative_exponent in core-c-bootstrap.
 *
 * Explicit typed `Some(x)` holds raw IEEE-754 bits in RtCoreEnum.payload while
 * a flat optional (`[f64].get`, `return x` into `f64?`) holds a tagged float.
 * Raw bits with low bits 0b010 (e.g. 0.1) must not be read through the lossy
 * inline TAG_FLOAT mask; NaN must stay unequal to itself and -0.0 == 0.0.
 *
 * Compile and link against the built core-c-bootstrap runtime archive (or
 * runtime_native.c, runtime_memory.c, runtime_memtrack.c and the host
 * providers in native_project/tools.rs; a standalone Windows link without the
 * capsule also needs the platform provider for rt_open_fd). Pass "trap" to
 * verify rt_trap_negative_exponent exits 1 with the interpreter's diagnostic.
 * Bug: doc/08_tracking/bug/jit_f64_list_get_some_compare_false_2026-12-09.md
 *      doc/08_tracking/bug/int_pow_negative_exponent_lanes_differ_2026-12-09.md
 */
#include "runtime.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static unsigned checks = 0;
#define CHECK(x)                                                                 \
    do {                                                                         \
        ++checks;                                                                \
        if (!(x)) {                                                              \
            fprintf(stderr, "FAIL line=%d check=%u\n", __LINE__, checks);        \
            return 1;                                                            \
        }                                                                        \
    } while (0)

static int64_t f64_bits(double d) {
    int64_t bits;
    memcpy(&bits, &d, sizeof(bits));
    return bits;
}

int main(int argc, char** argv) {
    if (argc > 1 && strcmp(argv[1], "trap") == 0) {
        rt_trap_negative_exponent();
        return 99;
    }

    const double values[] = {0.0, -0.0, 2.5, 0.1, 1e-300};
    for (unsigned i = 0; i < sizeof(values) / sizeof(values[0]); i++) {
        double x = values[i];
        int64_t raw_some = rt_enum_new(1, 0, f64_bits(x));
        int64_t box_some = rt_enum_new(1, 0, rt_value_float(x));
        int64_t flat = rt_value_float(x);
        int64_t tagged_raw = rt_option_float_tagged(raw_some);
        CHECK(rt_value_is_float(tagged_raw));
        CHECK(rt_value_as_float(tagged_raw) == x);
        CHECK(rt_native_eq(tagged_raw, flat) == 1);
        CHECK(rt_native_eq(rt_option_float_tagged(box_some), flat) == 1);
        CHECK(rt_native_eq(rt_option_float_tagged(flat), flat) == 1);
        CHECK(rt_native_eq(box_some, raw_some) == 1);
    }

    double nan = 0.0 / 0.0;
    int64_t nan_raw = rt_enum_new(1, 0, f64_bits(nan));
    int64_t nan_box = rt_enum_new(1, 0, rt_value_float(nan));
    CHECK(rt_native_eq(rt_option_float_tagged(nan_raw), rt_option_float_tagged(nan_raw)) == 0);
    CHECK(rt_native_eq(nan_box, nan_raw) == 0);

    int64_t neg0_raw = rt_enum_new(1, 0, f64_bits(-0.0));
    int64_t pos0_raw = rt_enum_new(1, 0, f64_bits(0.0));
    CHECK(rt_native_eq(rt_option_float_tagged(neg0_raw), rt_option_float_tagged(pos0_raw)) == 1);

    int64_t five_float = rt_enum_new(1, 0, f64_bits(5.0));
    CHECK(rt_native_eq(rt_option_float_tagged(rt_value_int(5)), rt_option_float_tagged(five_float)) == 1);
    CHECK(rt_native_eq(rt_option_float_tagged(rt_value_u64(5)), rt_option_float_tagged(five_float)) == 1);

    int64_t user_enum = rt_enum_new(7, 0, rt_value_float(1.5));
    CHECK(rt_option_float_tagged(user_enum) == user_enum);

    printf("rt_option_float_tagged_selfcheck: %u checks passed\n", checks);
    return 0;
}
