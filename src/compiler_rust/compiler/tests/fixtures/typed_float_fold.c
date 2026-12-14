#include "../../../../runtime/runtime_native.c"

enum test_case { PACKED, EMPTY, NAN_ELEMENT, SHRINK, TAGGED, GROW, NEGATIVE_ZERO, UNKNOWN };
static enum test_case mode;
static SplArray* source;
static int steps, generic_calls;
static int64_t initial_count, boxed_init;
extern int64_t spl_main(void);
extern double __real_rt_typed_f64_at(SplArray*, int64_t);

double __wrap_rt_typed_f64_at(SplArray* array, int64_t index) {
    if (!steps) initial_count = rt_heap_registry_count();
    steps++;
    return __real_rt_typed_f64_at(array, index);
}

extern int64_t __real_rt_value_float(double);
int64_t __wrap_rt_value_float(double value) {
    int64_t boxed = __real_rt_value_float(value);
    // Nothing else boxes between the fold's initial conversion and its call.
    if (!steps && mode == NEGATIVE_ZERO && value == 0.0 && signbit(value) && !boxed_init) boxed_init = boxed;
    return boxed;
}

extern int64_t __real_rt_array_reduce(SplArray*, int64_t, int64_t);

int64_t __wrap_rt_array_reduce(SplArray* array, int64_t init, int64_t closure) {
    generic_calls++;
    initial_count = rt_heap_registry_count();
    return __real_rt_array_reduce(array, init, closure);
}

int64_t fold_probe_keep(int64_t other) {
    return rt_closure_func_ptr(other) != 0;
}

int64_t fold_probe_unknown(void) {
    return mode == UNKNOWN;
}

int64_t fold_probe_values(void) {
    steps = generic_calls = 0;
    boxed_init = 0;
    source = mode == TAGGED ? rt_array_new(64) : rt_array_new_with_cap_f64(64);
    for (int i = 0; mode != EMPTY && mode != NEGATIVE_ZERO && i < (mode == GROW ? 1 : 64); i++) {
        if (mode == TAGGED) rt_array_push(source, rt_value_float(1.0));
        else rt_typed_f64_push(source, mode == NAN_ELEMENT ? NAN : 1.0);
    }
    return (int64_t)(uintptr_t)source;
}

int64_t fold_probe_observe(void) {
    if (mode == SHRINK) rt_array_clear(source);
    if (mode == GROW && steps == 1) rt_typed_f64_push(source, 1.0);
    return 0;
}

int64_t fold_probe_zero_init(void) {
    return mode == NEGATIVE_ZERO;
}

int64_t fold_probe_check(int64_t boxed) {
    double answer = rt_value_as_float(boxed);
    int expected_steps = mode == EMPTY || mode == NEGATIVE_ZERO ? 0 : mode == SHRINK ? 1 : mode == GROW ? 2 : 64;
    int correct = mode == EMPTY ? answer == 2.0 : mode == NEGATIVE_ZERO ? answer == 0.0 && signbit(answer)
        : mode == NAN_ELEMENT ? isnan(answer) : mode == SHRINK ? answer == 3.0
        : mode == GROW ? answer == 4.0 : answer == 66.0;
    int64_t growth = (steps || generic_calls) ? rt_heap_registry_count() - initial_count : 0;
    if (mode == UNKNOWN) return correct && generic_calls == 1 && steps == 0 && growth >= 63;
    if (mode == NEGATIVE_ZERO && (!boxed_init || boxed != boxed_init)) return 0;
    if (correct && !generic_calls && steps == expected_steps && growth <= 1) return 1;
    fprintf(stderr, "fold case=%d result=%g steps=%d heap growth=%lld\n", mode, answer, steps, (long long)growth);
    return 0;
}

int main(void) {
    for (mode = PACKED; mode <= UNKNOWN; mode++) {
        if (spl_main() != 1) return 1;
    }
    return 0;
}
