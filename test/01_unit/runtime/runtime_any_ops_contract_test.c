#include <math.h>
#include <stdint.h>
#include <string.h>

#include "runtime_any_ops.h"
#include "runtime_string_ffi.h"

static uint8_t copied_text[32];
static uint64_t copied_len;
int64_t rt_string_new(const uint8_t *data, uint64_t len) {
    copied_len = len;
    if (len > sizeof(copied_text)) return 0;
    if (data && len != 0) memcpy(copied_text, data, (size_t)len);
    return 77;
}

static uint64_t uint_boxes[64];
static int uint_box_count = 0;

static int is_float(int64_t value) { return (value & 7) == 2; }
int8_t rt_value_is_float(int64_t value) { return is_float(value); }
int8_t rt_value_is_u64(int64_t value) {
    if ((value & 7) != 1) return 0;
    int64_t idx = (value >> 3) - 1;
    return (idx >= 0 && idx < uint_box_count) ? 1 : 0;
}
int8_t rt_value_is_uint(int64_t value) { return rt_value_is_u64(value); }
int64_t rt_value_u64(int64_t bits) {
    int idx = uint_box_count++;
    uint_boxes[idx] = (uint64_t)bits;
    return (((int64_t)idx + 1) << 3) | 1;
}
int64_t rt_value_as_u64(int64_t value) {
    if (rt_value_is_uint(value)) return (int64_t)uint_boxes[(value >> 3) - 1];
    return value >> 3;
}
int64_t rt_value_int(int64_t value) { return value << 3; }
int64_t rt_value_as_int(int64_t value) {
    if (rt_value_is_uint(value)) return (int64_t)uint_boxes[(value >> 3) - 1];
    return value >> 3;
}
int64_t rt_value_float(double value) {
    uint64_t bits;
    memcpy(&bits, &value, sizeof(bits));
    return (int64_t)((bits & ~UINT64_C(7)) | UINT64_C(2));
}
double rt_value_as_float(int64_t value) {
    uint64_t bits = (uint64_t)value & ~UINT64_C(7);
    double result;
    memcpy(&result, &bits, sizeof(result));
    return result;
}

/* No text goes through this program. */
int64_t rt_string_eq(int64_t left, int64_t right) { (void)left; (void)right; return 0; }
int64_t rt_text_cmp_any(int64_t left, int64_t right) { return left - right; }

int main(void) {
    int64_t eight = rt_value_int(8), three = rt_value_int(3);
    if (rt_value_as_int(rt_any_sub(eight, three)) != 5) return 1;
    if (rt_value_as_int(rt_any_mul(eight, three)) != 24) return 2;
    if (rt_value_as_int(rt_any_div(eight, three)) != 2) return 3;
    if (rt_value_as_int(rt_any_mod(eight, three)) != 2) return 4;
    if (rt_value_as_int(rt_any_div(eight, rt_value_int(0))) != 0) return 5;
    if (rt_any_lt(three, eight) != 1 || rt_any_ge(three, eight) != 0) return 7;
    int64_t half = rt_value_float(0.5), two = rt_value_float(2.0);
    if (fabs(rt_value_as_float(rt_any_mul(half, two)) - 1.0) > 1e-12) return 8;
    if (rt_any_le(half, two) != 1 || rt_any_gt(half, two) != 0) return 9;
    char foreign[] = "hello";
    if (rt_cstring_to_text(foreign) != 77) return 10;
    if (copied_len != 5 || memcmp(copied_text, "hello", 5) != 0) return 11;
    foreign[0] = 'X';
    if (copied_text[0] != 'h') return 12;
    if (rt_cstring_to_text(0) != 77 || copied_len != 0) return 13;
    /* Unsigned wide u64 above 2^63 (native_list_u64_above_i63_read_as_signed_2026-12-24). */
    int64_t big_u = rt_value_u64((int64_t)UINT64_C(9223372036854775818));
    int64_t eight_u = rt_value_u64(8);
    int64_t zero_u = rt_value_u64(0);
    int64_t neg_one = rt_value_int(-1);
    int64_t sub1 = rt_any_sub(big_u, rt_value_int(1));
    if (!rt_value_is_uint(sub1) || (uint64_t)rt_value_as_u64(sub1) != UINT64_C(9223372036854775817)) return 14;
    int64_t div2 = rt_any_div(big_u, rt_value_int(2));
    if (!rt_value_is_uint(div2) || (uint64_t)rt_value_as_u64(div2) != UINT64_C(4611686018427387909)) return 15;
    int64_t mod3 = rt_any_mod(big_u, rt_value_int(3));
    if ((uint64_t)rt_value_as_u64(mod3) != 0) return 16;
    int64_t mul1 = rt_any_mul(big_u, rt_value_int(1));
    if (!rt_value_is_uint(mul1) || (uint64_t)rt_value_as_u64(mul1) != UINT64_C(9223372036854775818)) return 17;
    int64_t wrap_sub = rt_any_sub(zero_u, rt_value_int(1));
    if (!rt_value_is_uint(wrap_sub) || (uint64_t)rt_value_as_u64(wrap_sub) != UINT64_MAX) return 18;
    if ((uint64_t)rt_value_as_u64(rt_any_div(big_u, rt_value_int(0))) != 0) return 19;
    if ((uint64_t)rt_value_as_u64(rt_any_mod(big_u, rt_value_int(0))) != 0) return 20;
    if (rt_any_gt(big_u, eight_u) != 1 || rt_any_lt(big_u, eight_u) != 0) return 21;
    if (rt_any_ge(big_u, eight) != 1 || rt_any_le(big_u, eight) != 0) return 22;
    if (rt_any_gt(big_u, neg_one) != 1 || rt_any_lt(big_u, neg_one) != 0) return 23;
    if (rt_any_lt(neg_one, big_u) != 1 || rt_any_gt(neg_one, big_u) != 0) return 24;
    if (rt_any_gt(zero_u, neg_one) != 1 || rt_any_lt(neg_one, zero_u) != 1) return 25;
    if (rt_value_as_float(rt_any_sub(big_u, half)) < 9.0e18) return 26;
    return 0;
}
