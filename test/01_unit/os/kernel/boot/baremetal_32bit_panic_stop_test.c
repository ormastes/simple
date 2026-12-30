/* Guest program for baremetal_32bit_panic_stop_test.shs. Linked with the boot runtime of
 * x86_32 or arm32; the number of the stop to try comes from the linker. */
#include <stdint.h>

void rt_print_str(const char *text, int64_t len);
uint64_t rt_string_new(uint32_t data, uint64_t len);
void rt_panic(const char *text, int64_t len);
void rt_abort(uint64_t message);
uint64_t rt_assert(uint64_t condition);
uint64_t rt_assert_eq(uint64_t a, uint64_t b);
uint64_t rt_assert_ne(uint64_t a, uint64_t b);

/* Lets a runtime without the index check link, so that the run shows it going on. */
__attribute__((weak)) int64_t __simple_intrinsic_bounds_check(int64_t index, int64_t len)
{
    (void)index; (void)len;
    return 0;
}

extern char probe_stop_id[];

#define LINE(text) rt_print_str(text "\n", sizeof(text "\n") - 1)

static char zeros[5000];

void spl_start(void)
{
    int id = (int)(uintptr_t)probe_stop_id;
    /* Values are tagged: 8 is the integer 1, 11 is true. These must return. */
    rt_assert(8); rt_assert(11);
    rt_assert_eq(24, 24); rt_assert_ne(24, 32);
    __simple_intrinsic_bounds_check(1, 2);
    LINE("[probe] passed");
    if (id == 1) __simple_intrinsic_bounds_check(2, 2);
    if (id == 2) __simple_intrinsic_bounds_check(-3, 2);
    if (id == 3) __simple_intrinsic_bounds_check((int64_t)1 << 32, 2);
    if (id == 4) rt_panic("no memory", 9);
    if (id == 5) rt_abort(rt_string_new((uint32_t)(uintptr_t)"no disk", 7));
    if (id == 6) rt_assert(0);
    if (id == 7) rt_assert(19);
    if (id == 8) rt_assert(3);
    if (id == 9) rt_assert_eq(24, 32);
    if (id == 10) rt_assert_ne(24, 24);
    for (uint32_t i = 0; i < sizeof(zeros); i++) zeros[i] = '0';
    /* A caller may leave the upper half of the length undefined. */
    if (id == 11) rt_panic(zeros, (int64_t)(((uint64_t)0xdeadbeefu << 32) | 9u));
    LINE("[probe] went on");
    for (;;) { }
}
