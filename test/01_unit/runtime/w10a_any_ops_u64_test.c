#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "runtime_any_ops.h"

/* Strong mock definitions mimicking runtime_native.c's tagged/boxed u64 ABI
 * so we exercise runtime_any_ops.c end-to-end under ASan/UBSan. */
#define MOCK_MAX_BOXES 1024
typedef struct MockBox {
    int kind; /* 1 = u64, 2 = float */
    uint64_t u64_val;
    double f64_val;
} MockBox;

static MockBox mock_boxes[MOCK_MAX_BOXES];
static int mock_next_box = 0;

static MockBox *find_box(int64_t value) {
    if ((value & 7) != 1) return NULL;
    uintptr_t p = (uintptr_t)((uint64_t)value & ~UINT64_C(7));
    for (int i = 0; i < mock_next_box; i++) {
        if ((uintptr_t)&mock_boxes[i] == p) return &mock_boxes[i];
    }
    return NULL;
}

int64_t rt_value_int(int64_t value) { return (int64_t)((uint64_t)value << 3); }
int64_t rt_value_as_int(int64_t value) {
    MockBox *b = find_box(value);
    if (b && b->kind == 1) return (int64_t)b->u64_val;
    return value >> 3;
}
int64_t rt_value_u64(int64_t bits) {
    assert(mock_next_box < MOCK_MAX_BOXES);
    MockBox *b = &mock_boxes[mock_next_box++];
    b->kind = 1;
    b->u64_val = (uint64_t)bits;
    b->f64_val = 0.0;
    return (int64_t)(((uint64_t)(uintptr_t)b) | UINT64_C(1));
}
int8_t rt_value_is_u64(int64_t value) {
    MockBox *b = find_box(value);
    return (b && b->kind == 1) ? 1 : 0;
}
int64_t rt_value_as_u64(int64_t value) {
    MockBox *b = find_box(value);
    if (b && b->kind == 1) return (int64_t)b->u64_val;
    return value >> 3;
}
int64_t rt_value_float(double value) {
    assert(mock_next_box < MOCK_MAX_BOXES);
    MockBox *b = &mock_boxes[mock_next_box++];
    b->kind = 2;
    b->u64_val = 0;
    b->f64_val = value;
    return (int64_t)(((uint64_t)(uintptr_t)b) | UINT64_C(1));
}
int8_t rt_value_is_float(int64_t value) {
    MockBox *b = find_box(value);
    return (b && b->kind == 2) ? 1 : 0;
}
double rt_value_as_float(int64_t value) {
    MockBox *b = find_box(value);
    assert(b && b->kind == 2);
    return b->f64_val;
}
int64_t rt_string_eq(int64_t left, int64_t right) { (void)left; (void)right; return 0; }
int64_t rt_text_cmp_any(int64_t left, int64_t right) { (void)left; (void)right; return 0; }

int main(void) {
    /* Exact reproducer from native_list_u64_above_i63_read_as_signed_2026-12-24:
     * d = [9223372036854775818 as u64, 8 as u64] */
    uint64_t big_val = UINT64_C(9223372036854775818);
    int64_t d0 = rt_value_u64((int64_t)big_val);
    int64_t d1 = rt_value_int(8);
    int64_t one = rt_value_int(1);
    int64_t two = rt_value_int(2);
    int64_t ten = rt_value_int(10);
    int64_t zero = rt_value_int(0);
    int64_t neg1 = rt_value_int(-1);

    /* d[0] - 1 == 9223372036854775817 */
    int64_t sub_res = rt_any_sub(d0, one);
    assert(rt_value_is_u64(sub_res) == 1);
    assert((uint64_t)rt_value_as_u64(sub_res) == UINT64_C(9223372036854775817));

    /* d[0] / 2 == 4611686018427387909 */
    int64_t div_res = rt_any_div(d0, two);
    assert(rt_value_is_u64(div_res) == 1);
    assert((uint64_t)rt_value_as_u64(div_res) == UINT64_C(4611686018427387909));

    /* d[0] % 10 == 8 (fits in tagged immediate!) */
    int64_t mod_res = rt_any_mod(d0, ten);
    assert(rt_value_is_u64(mod_res) == 0);
    assert(rt_value_as_int(mod_res) == 8);

    /* d[0] * 1 == d[0] */
    int64_t mul_res = rt_any_mul(d0, one);
    assert(rt_value_is_u64(mul_res) == 1);
    assert((uint64_t)rt_value_as_u64(mul_res) == big_val);

    /* Division / modulo by zero return 0 */
    assert(rt_value_as_int(rt_any_div(d0, zero)) == 0);
    assert(rt_value_as_int(rt_any_mod(d0, zero)) == 0);

    /* Ordering: d[0] > d[1] and against 0, -1, and equal value */
    assert(rt_any_gt(d0, d1) == 1);
    assert(rt_any_ge(d0, d1) == 1);
    assert(rt_any_lt(d0, d1) == 0);
    assert(rt_any_le(d0, d1) == 0);
    assert(rt_any_lt(d1, d0) == 1);
    assert(rt_any_gt(d1, d0) == 0);

    assert(rt_any_gt(d0, neg1) == 1);
    assert(rt_any_ge(d0, neg1) == 1);
    assert(rt_any_lt(d0, neg1) == 0);
    assert(rt_any_le(d0, neg1) == 0);
    assert(rt_any_lt(neg1, d0) == 1);
    assert(rt_any_gt(neg1, d0) == 0);

    assert(rt_any_le(d0, d0) == 1);
    assert(rt_any_ge(d0, d0) == 1);
    assert(rt_any_lt(d0, d0) == 0);
    assert(rt_any_gt(d0, d0) == 0);

    /* UINT64_MAX edge cases */
    int64_t umax = rt_value_u64((int64_t)UINT64_MAX);
    assert((uint64_t)rt_value_as_u64(rt_any_div(umax, two)) == (UINT64_MAX / 2));
    assert(rt_value_as_int(rt_any_mod(umax, rt_value_int(16))) == 15);
    assert(rt_any_gt(umax, d0) == 1);
    assert(rt_any_lt(d0, umax) == 1);

    /* Float promotion uses unsigned magnitude, not signed negative value */
    int64_t f_zero = rt_value_float(0.0);
    int64_t f_sub = rt_any_sub(d0, f_zero);
    assert(rt_value_is_float(f_sub) == 1);
    assert(rt_value_as_float(f_sub) > 9.0e18);
    assert(rt_any_gt(d0, f_zero) == 1);
    assert(rt_any_lt(d0, f_zero) == 0);

    /* Regular signed ints stay unaffected */
    assert(rt_value_as_int(rt_any_sub(rt_value_int(8), rt_value_int(3))) == 5);
    assert(rt_value_as_int(rt_any_div(rt_value_int(-9), rt_value_int(2))) == -4);
    assert(rt_any_lt(neg1, one) == 1);
    assert(rt_any_gt(neg1, one) == 0);

    /* Compact boundary: (INT64_MAX >> 3) + 1 must box; INT64_MAX >> 3 stays inline */
    uint64_t max_inline = (uint64_t)(INT64_MAX >> 3);
    int64_t boxed_boundary = rt_value_u64((int64_t)(max_inline + 1));
    int64_t stepped_down = rt_any_sub(boxed_boundary, one);
    assert(rt_value_is_u64(stepped_down) == 0);
    assert((uint64_t)rt_value_as_int(stepped_down) == max_inline);

    printf("PASS w10a_any_ops_u64_test\n");
    return 0;
}
