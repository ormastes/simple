#include "runtime_any_ops.h"
#include "runtime.h"

#include <limits.h>
#include <math.h>

int64_t rt_text_cmp_any(int64_t left, int64_t right); /* runtime_native.c */

/* runtime_native.c provides strong definitions of rt_value_is_u64,
 * rt_value_as_u64, and rt_value_u64. Standalone ELF contract tests that link
 * only minimal rt_value_* mocks use these weak fallbacks. Suppress under
 * Stage-4 builds (SIMPLE_STAGE4_RUNTIME_NO_CTORS) and core-C standalone
 * bundles (SIMPLE_CORE_C_STANDALONE), which always link runtime_native.c as
 * the single strong owner and reject weak+strong archive/lane overlaps
 * (matching runtime_core_host_services.c and runtime_file_view.c). */
#if defined(__ELF__) && !defined(SIMPLE_STAGE4_RUNTIME_NO_CTORS) && !defined(SIMPLE_CORE_C_STANDALONE) && (defined(__GNUC__) || defined(__clang__))
__attribute__((weak)) int8_t rt_value_is_u64(int64_t value) { (void)value; return 0; }
__attribute__((weak)) int64_t rt_value_as_u64(int64_t value) { return rt_value_as_int(value); }
__attribute__((weak)) int64_t rt_value_u64(int64_t bits) { return rt_value_int(bits); }
#else
extern int8_t rt_value_is_u64(int64_t value);
extern int64_t rt_value_as_u64(int64_t value);
extern int64_t rt_value_u64(int64_t bits);
#endif

/* [S10] Unified u64 dynamic arithmetic policy across C, Rust, Simple-Core,
 * and interpreter: whenever either integer operand is RT_VALUE_HEAP_UINT,
 * promote both operands to 64-bit unsigned wrapping arithmetic (U64 rank > I64
 * rank), never falling back to a signed (int64_t) cast on u64 >= 2^63 when
 * paired with a negative i64. Ordered comparisons keep mathematical mixed-sign
 * ordering below (negative i64 < any u64). */
static int any_is_u64_operand_pair(int64_t left, int64_t right) {
    return rt_value_is_u64(left) != 0 || rt_value_is_u64(right) != 0;
}

static uint64_t any_as_u64(int64_t value) {
    return rt_value_is_u64(value) ? (uint64_t)rt_value_as_u64(value)
                                  : (uint64_t)rt_value_as_int(value);
}

static int64_t any_box_u64(uint64_t value) {
    if (value <= (uint64_t)(INT64_MAX >> 3)) return rt_value_int((int64_t)value);
    return rt_value_u64((int64_t)value);
}

static double any_as_f64(int64_t value) {
    if (rt_value_is_float(value)) return rt_value_as_float(value);
    if (rt_value_is_u64(value)) return (double)(uint64_t)rt_value_as_u64(value);
    return (double)rt_value_as_int(value);
}

int64_t rt_any_sub(int64_t left, int64_t right) {
    if (rt_value_is_float(left) || rt_value_is_float(right))
        return rt_value_float(any_as_f64(left) - any_as_f64(right));
    if (any_is_u64_operand_pair(left, right))
        return any_box_u64(any_as_u64(left) - any_as_u64(right));
    return rt_value_int(rt_value_as_int(left) - rt_value_as_int(right));
}

int64_t rt_any_mul(int64_t left, int64_t right) {
    if (rt_value_is_float(left) || rt_value_is_float(right))
        return rt_value_float(any_as_f64(left) * any_as_f64(right));
    if (any_is_u64_operand_pair(left, right))
        return any_box_u64(any_as_u64(left) * any_as_u64(right));
    return rt_value_int(rt_value_as_int(left) * rt_value_as_int(right));
}

int64_t rt_any_div(int64_t left, int64_t right) {
    if (rt_value_is_float(left) || rt_value_is_float(right))
        return rt_value_float(any_as_f64(left) / any_as_f64(right));
    if (any_is_u64_operand_pair(left, right)) {
        uint64_t l = any_as_u64(left), r = any_as_u64(right);
        return r == 0 ? rt_value_int(0) : any_box_u64(l / r);
    }
    int64_t l = rt_value_as_int(left), r = rt_value_as_int(right);
    return rt_value_int(r == 0 || (l == INT64_MIN && r == -1) ? 0 : l / r);
}

int64_t rt_any_mod(int64_t left, int64_t right) {
    if (rt_value_is_float(left) || rt_value_is_float(right))
        return rt_value_float(fmod(any_as_f64(left), any_as_f64(right)));
    if (any_is_u64_operand_pair(left, right)) {
        uint64_t l = any_as_u64(left), r = any_as_u64(right);
        return r == 0 ? rt_value_int(0) : any_box_u64(l % r);
    }
    int64_t l = rt_value_as_int(left), r = rt_value_as_int(right);
    return rt_value_int(r == 0 || (l == INT64_MIN && r == -1) ? 0 : l % r);
}

#define ANY_ORDERED(name, op) \
int64_t name(int64_t left, int64_t right) { \
    if (((left | right) & 7) && rt_string_eq(left, left) && rt_string_eq(right, right)) \
        return rt_text_cmp_any(left, right) op 0; \
    if (rt_value_is_float(left) || rt_value_is_float(right)) \
        return any_as_f64(left) op any_as_f64(right); \
    int left_u = rt_value_is_u64(left) != 0; \
    int right_u = rt_value_is_u64(right) != 0; \
    if (left_u || right_u) { \
        if (!left_u && rt_value_as_int(left) < 0) return (-1) op 0; \
        if (!right_u && rt_value_as_int(right) < 0) return 1 op 0; \
        return any_as_u64(left) op any_as_u64(right); \
    } \
    return rt_value_as_int(left) op rt_value_as_int(right); \
}
ANY_ORDERED(rt_any_lt, <)
ANY_ORDERED(rt_any_gt, >)
ANY_ORDERED(rt_any_le, <=)
ANY_ORDERED(rt_any_ge, >=)
#undef ANY_ORDERED
