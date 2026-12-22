/* Compiled code calls rt_print_str and its siblings with (address, length).
 * RUNTIME is the source under test. With CHECK_TYPES only the signatures are
 * checked; otherwise the functions run and their output is compared. */
#include <stdint.h>
#ifdef CHECK_OUTPUT_SERIAL
static char out[256];
static unsigned used;
static void serial_putchar(char c) { if (used < sizeof(out)) out[used++] = c; }
#endif
#include RUNTIME

#define SAME_TYPE(function) \
    _Static_assert(__builtin_types_compatible_p(__typeof__(&function), void (*)(const char *, int64_t)), \
                   #function " does not take (address, length)")
SAME_TYPE(rt_print_str);
SAME_TYPE(rt_println_str);
SAME_TYPE(rt_eprint_str);
SAME_TYPE(rt_eprintln_str);

#ifndef CHECK_TYPES
/* The odd address has the heap tag in its low bits, and nothing after the
 * length may be printed. */
static _Alignas(16) const char text[] = "?abcdefgh";

int main(void)
{
    rt_print_str(text + 1, 3);
    rt_print_str(text + 1, 0);
    rt_print_str(0, 4);
    rt_print_str(text + 1, -1);
    rt_println_str(text + 2, 2);
    rt_eprint_str(text + 7, 1);
    rt_eprintln_str(text + 4, 4);
#ifdef CHECK_OUTPUT_SERIAL
    static const char expected[] = "abcbc\r\ngdefg\r\n";
    if (used != sizeof(expected) - 1) return 1;
    for (unsigned i = 0; i < used; i++) if (out[i] != expected[i]) return 2;
#endif
    return 0;
}
#endif
