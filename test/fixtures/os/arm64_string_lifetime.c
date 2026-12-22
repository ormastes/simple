/* Exercise the real ARM64 string ownership ABI without the hosted runtime. */
#include <stdint.h>

extern int64_t rt_string_new(int64_t data, int64_t size);
extern int64_t rt_string_new_literal(int64_t data, int64_t size);
extern int64_t rt_strlen(int64_t value);
extern int64_t rt_string_free(int64_t value);
extern int8_t rt_rc_retain(int64_t value);
extern int64_t rt_array_push(int64_t array, int64_t value);
extern int64_t rt_array_get(int64_t array, int64_t index);
extern int64_t rt_string_repeat(int64_t value, int64_t count);
extern int64_t rt_array_fill(int64_t array, int64_t value);
extern int64_t rt_array_fill_span(int64_t array, int64_t offset, int64_t count, int64_t value);
extern int64_t rt_array_new(int64_t capacity);
extern int64_t rt_object_unscoped(int64_t value);
extern int64_t rt_object_release_ok(int64_t token);
extern int64_t rt_raw_i64_to_string(int64_t raw);
extern int64_t rt_string_eq(int64_t left, int64_t right);

/* Keep the stack clear of the runtime's large BSS and enable SIMD. */
__asm__(".text\n.global probe_start\nprobe_start:\n"
        "ldr x0,=0x7f000000\nmov sp,x0\nmov x0,#0x300000\n"
        "msr cpacr_el1,x0\nisb\nbl probe\nb .");

static void serial(const char *message)
{
    while (*message) *(volatile unsigned *)0x09000000 = *message++;
}

static int check_reuse(const char *bytes, int64_t size)
{
    int64_t first = rt_string_new((intptr_t)bytes, size);
    if (rt_strlen(first) != size || rt_string_free(first) != 1 ||
        rt_string_free(first) != 0) return 0;
    int64_t second = rt_string_new((intptr_t)bytes, size);
    return second == first && rt_strlen(second) == size && rt_string_free(second) == 1;
}

void probe(void)
{
    static const char literal[] = "cached string";
    static const char large[8192] = "large string";
    if (!check_reuse("short string", sizeof("short string") - 1)) return;
    serial("ARM64 STRING SHORT REUSE OK\n");
    if (!check_reuse(large, sizeof(large))) return;
    serial("ARM64 STRING LARGE REUSE OK\n");

    int64_t cached = rt_string_new_literal((intptr_t)literal, sizeof(literal) - 1);
    if (rt_strlen(cached) != sizeof(literal) - 1 || rt_string_free(cached) != 0 ||
        rt_string_new_literal((intptr_t)literal, sizeof(literal) - 1) != cached ||
        rt_strlen(cached) != sizeof(literal) - 1) return;
    serial("ARM64 STRING LITERAL OK\n");

    int64_t shared = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    if (!rt_rc_retain(shared) || rt_string_free(shared) != 0 ||
        rt_strlen(shared) != sizeof(literal) - 1 || rt_string_free(shared) != 1 ||
        rt_string_free(shared) != 0) return;
    serial("ARM64 STRING RETAIN OK\n");

    int64_t array = rt_array_new(1);
    if (rt_string_free(0) != 0 || rt_string_free(1) != 0 ||
        rt_string_free((intptr_t)literal) != 0 || rt_string_free(array) != 0) return;
    serial("ARM64 STRING INVALID FREE OK\n");

    int64_t element = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    array = rt_array_push(array, element);
    if (rt_string_free(element) || rt_array_get(array, 0) != element ||
        rt_strlen(element) != sizeof(literal) - 1) return;
    int64_t original = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    int64_t alias = rt_string_repeat(original, 8); /* tagged 1 */
    if (alias != original || rt_string_free(original) ||
        rt_strlen(alias) != sizeof(literal) - 1 || !rt_string_free(alias)) return;
    serial("ARM64 STRING ALIASES OK\n");

    int64_t fill = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    rt_array_fill(array, fill);
    if (rt_string_free(fill) || rt_array_get(array, 0) != fill) return;
    int64_t span = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    if (rt_array_fill_span(array, 0, 1, span) || rt_string_free(span) ||
        rt_array_get(array, 0) != span || rt_strlen(span) != sizeof(literal) - 1) return;
    int64_t unused = rt_string_new((intptr_t)literal, sizeof(literal) - 1);
    if (rt_array_fill_span(array, 0, 0, unused) ||
        rt_array_fill_span(array, 0, 2, unused) != -1 ||
        rt_array_get(array, 0) != span || rt_string_free(unused) != 1) return;
    serial("ARM64 STRING FILLS OK\n");

    /* No scopes on this guest: a heap value is unowned (1), anything else has
     * no token (0), and only the unowned token admits a release. */
    if (rt_object_unscoped(array) != 1 || rt_object_unscoped(0) != 0 ||
        rt_object_unscoped(1) != 0 || rt_object_unscoped(array + 1) != 0 ||
        rt_object_release_ok(1) != 1 || rt_object_release_ok(0) != 0 ||
        rt_object_release_ok(-1) != 0 || rt_object_release_ok(3) != 0) return;
    serial("ARM64 STRING OBJECT TOKENS OK\n");

    /* Nine or more digits make the reversal loop worth merging or vectorizing. */
    static const char digits[] = "-1234567890123456789";
    int64_t expected = rt_string_new((intptr_t)digits, sizeof(digits) - 1);
    int64_t number = rt_raw_i64_to_string(-1234567890123456789);
    if (rt_strlen(number) != sizeof(digits) - 1 || !rt_string_eq(number, expected)) return;
    serial("ARM64 STRING INTEGER OK\n");

    register uint64_t off __asm__("x0") = 0x84000008U;
    __asm__ volatile("hvc #0" : "+r"(off) : : "memory");
}
