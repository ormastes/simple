/* Runs the PRODUCTION SimpleOS x86_64 boot runtime as an ordinary user process.
 *
 * Port I/O is privileged, so each in/out instruction traps with SIGSEGV; the
 * handler below emulates the few ports the runtime touches: the UART status
 * register, PCI config space with one VGA device, and the Bochs dispi
 * registers. That lets the probe go through the same public entry points a
 * guest uses, instead of writing the runtime's globals directly. */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <sys/syscall.h>
#include <ucontext.h>

typedef int64_t RV;

extern RV unsafe_addr_of(RV v);
extern RV rt_string_new(RV ptr, RV len);
extern RV rt_dict_new(RV capacity);
extern RV rt_dict_len(RV dict);
extern RV rt_dict_keys(RV dict);
extern RV rt_index_set(RV coll, RV key, RV value);
extern RV rt_index_get(RV coll, RV key);
extern RV rt_contains(RV coll, RV key);
extern RV rt_len(RV coll);
extern RV rt_gui_set_fb(RV addr, RV width);
extern RV rt_gui_fill4(RV xy, RV wh, RV color, RV unused);
extern RV rt_index_of(RV coll, RV needle);
extern RV rt_collection_remove(RV coll, RV key);
extern int64_t rt_slice_text_bytes(int64_t v, int64_t start, int64_t end, int64_t step);
extern RV rt_array_new(RV capacity);
extern signed char rt_array_push(RV arr, RV value);
extern void rt_array_free(RV arr) __attribute__((weak));
extern RV rt_string_find(RV s, RV needle);
extern RV rt_string_new_literal(RV data, RV len);
extern RV rt_string_rfind(RV s, RV needle);
/* Weak: the kernel link binds a missing one to a silent "return 0" stub, so
 * absence has to be reported here instead of crashing the probe. */
extern signed char rt_dict_contains(RV dict, RV key) __attribute__((weak));
extern RV rt_dict_copy(RV dict) __attribute__((weak));
extern signed char rt_dict_remove(RV dict, RV key) __attribute__((weak));
extern RV rt_string_parse_int(RV s) __attribute__((weak));
/* Real f64 signatures, as compiled code calls them (runtime_sffi.rs). */
extern RV rt_value_float(double f);
extern double rt_value_as_float(RV v);
extern RV rt_string_to_float(RV s);
extern RV rt_array_join(RV arr, RV sep);
extern int64_t rt_option_float_tag(RV v) __attribute__((weak));
extern int64_t rt_option_float_bits(RV v) __attribute__((weak));
extern signed char rt_array_extend_i64(RV dst, RV src, int64_t count) __attribute__((weak));
extern RV rt_bytes_alloc(RV len);
extern RV rt_array_clear(RV arr);
extern RV rt_typed_words_u32_push(RV arr, RV raw);
extern void rt_typed_words_byte_write_trap(void) __attribute__((weak));
extern void rt_typed_f64_store_type_trap(void) __attribute__((weak));
extern int64_t rt_value_not_callable(int64_t callee) __attribute__((weak));
extern RV rt_any_add(RV l, RV r);
extern RV rt_any_sub(RV l, RV r) __attribute__((weak));
extern RV rt_any_mul(RV l, RV r) __attribute__((weak));
extern RV rt_any_div(RV l, RV r) __attribute__((weak));
extern signed char rt_any_gt(RV l, RV r) __attribute__((weak));
extern signed char rt_any_ge(RV l, RV r) __attribute__((weak));
extern int64_t rt_any_cast_int(RV v) __attribute__((weak));
extern int64_t rt_value_unbox_int(RV v);
extern RV rt_native_eq(RV a, RV b);
extern RV rt_native_neq(RV a, RV b);
extern RV rt_string_eq(RV a, RV b);
extern RV rt_text_eq_any(RV a, RV b);
extern RV rt_tuple_new(RV len);
extern RV rt_tuple_set(RV tuple, RV index, RV value);
extern RV rt_enum_new(RV enum_id, RV discriminant, RV payload);
extern RV rt_value_int(RV i);
extern RV rt_value_u64(RV bits);
extern RV rt_value_as_int(RV v);
extern RV rt_value_as_bool(RV v);
extern RV rt_value_truthy(RV v);
extern RV rt_value_to_string(RV v);
extern int64_t rt_to_int_dynamic(int64_t v);
extern uint64_t rt_baremetal_heap_free_bytes(void) __attribute__((weak));
extern void rt_baremetal_heap_report(int64_t revision) __attribute__((weak));
extern uint64_t rt_baremetal_heap_live_bytes(void) __attribute__((weak));
/* Height-carrying form (arm64 already has it). Optional: a runtime may instead
 * keep the mode the driver programmed. */
extern RV rt_gui_set_fb_size(RV addr, RV width, RV height) __attribute__((weak));

#define FB_ADDR 0x40000000UL
#define TAG_INT(v) ((RV)((uint64_t)(v) << 3))
#define TRUE_VALUE ((RV)11)
#define FALSE_VALUE ((RV)19)
#define NIL_VALUE ((RV)3)

static long sys6(long n, long a, long b, long c, long d, long e, long f)
{
    register long r10 __asm__("r10") = d;
    register long r8 __asm__("r8") = e;
    register long r9 __asm__("r9") = f;
    long r;
    __asm__ volatile("syscall" : "=a"(r)
                     : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                     : "rcx", "r11", "memory");
    return r;
}

static void put(const char *s)
{
    long n = 0;
    while (s[n]) n++;
    sys6(SYS_write, 1, (long)s, n, 0, 0, 0);
}

static void put_num(uint64_t v)
{
    char b[24];
    int i = 23;
    b[i] = 0;
    do { b[--i] = (char)('0' + v % 10); v /= 10; } while (v);
    put(b + i);
}

static uint16_t g_dispi[16];
static uint16_t g_dispi_index;
static uint32_t g_pci_addr;

static char serial_text[8192]; /* COM1 output since serial_len was reset */
static unsigned serial_len = 0;

static void port_out(uint16_t port, uint32_t v)
{
    if (port == 0x3F8 && serial_len + 1 < sizeof serial_text) serial_text[serial_len++] = (char)v;
    if (port == 0x1CE) g_dispi_index = (uint16_t)(v & 15);
    else if (port == 0x1CF) g_dispi[g_dispi_index] = (uint16_t)v;
    else if (port == 0xCF8) g_pci_addr = v;
}

static uint32_t port_in(uint16_t port)
{
    if (port == 0x3FD) return 0x60; /* transmitter empty, no input */
    if (port == 0x1CF) return g_dispi[g_dispi_index];
    if (port == 0xCFC) {
        if (((g_pci_addr >> 11) & 31) != 1) return 0xFFFFFFFFu;
        switch (g_pci_addr & 0xFC) {
        case 0x00: return 0x11111234u;
        case 0x08: return 0x03000000u;
        case 0x10: return (uint32_t)FB_ADDR;
        default: return 0;
        }
    }
    return 0;
}

static void on_trap(int sig, siginfo_t *info, void *ctx)
{
    (void)info;
    greg_t *r = ((ucontext_t *)ctx)->uc_mcontext.gregs;
    const uint8_t *p = (const uint8_t *)r[REG_RIP];
    int word = 0, n = 0;
    if (p[n] == 0x66) { word = 1; n++; }
    uint8_t op = p[n++];
    uint16_t port = (uint16_t)r[REG_RDX];
    if (op >= 0xE4 && op <= 0xE7) port = p[n++];
    else if (op < 0xEC || op > 0xEF) {
        put("probe: unexpected fault signal=");
        put_num((uint64_t)sig);
        put(" rip=");
        put_num((uint64_t)r[REG_RIP]);
        put("\n");
        sys6(SYS_exit_group, 3, 0, 0, 0, 0, 0);
    }
    uint64_t mask = !(op & 1) ? 0xFF : word ? 0xFFFF : 0xFFFFFFFF;
    if (op & 2) port_out(port, (uint32_t)((uint64_t)r[REG_RAX] & mask));
    else {
        uint64_t keep = mask == 0xFFFFFFFF ? 0 : (uint64_t)r[REG_RAX] & ~mask;
        r[REG_RAX] = (greg_t)(keep | (port_in(port) & mask));
    }
    r[REG_RIP] += n;
}

__asm__(".globl probe_restorer\nprobe_restorer:\n mov $15, %eax\n syscall\n");
extern void probe_restorer(void);
struct kernel_sigaction { void *handler; unsigned long flags; void *restorer; unsigned long mask; };

static int g_bad;

static void want(const char *what, uint64_t got, uint64_t expected)
{
    if (got == expected) return;
    g_bad = 1;
    put("  mismatch: ");
    put(what);
    put(" got=");
    put_num(got);
    put(" want=");
    put_num(expected);
    put("\n");
}

static RV text(const char *s)
{
    long n = 0;
    while (s[n]) n++;
    return rt_string_new((RV)(uintptr_t)s, n);
}

static uint32_t px(uint64_t w, uint64_t x, uint64_t y)
{
    return ((volatile uint32_t *)FB_ADDR)[y * w + x];
}

/* The driver has programmed w x h; the hand-off to the runtime must keep that
 * mode, and a full-screen fill must reach the last row and stop there. */
static void scanout_case(uint32_t w, uint32_t h)
{
    g_dispi[4] = 0;
    g_dispi[1] = (uint16_t)w;
    g_dispi[2] = (uint16_t)h;
    g_dispi[3] = 32;
    g_dispi[6] = (uint16_t)w;
    g_dispi[4] = 0x41;
    if (rt_gui_set_fb_size) rt_gui_set_fb_size((RV)FB_ADDR, w, h);
    else rt_gui_set_fb((RV)FB_ADDR, w);
    ((volatile uint32_t *)FB_ADDR)[(uint64_t)h * w] = 0x55u;
    rt_gui_fill4(0, (RV)(((uint64_t)w << 32) | (h + 100u)), (RV)(0x00100000u + h), 0);
    want("display mode width", g_dispi[1], w);
    want("display mode height", g_dispi[2], h);
    want("display enabled", g_dispi[4] & 1, 1);
    want("first row pixel", px(w, 0, 0), 0x00100000u + h);
    want("last row pixel", px(w, w - 1, h - 1), 0x00100000u + h);
    want("pixel after the last row", px(w, 0, h), 0x55u);
}

static void dict_case(void)
{
    RV d = rt_dict_new(0);
    want("new dict length", (uint64_t)rt_len(d), 0);
    want("new dict contains key", (uint64_t)rt_contains(d, text("div")) & 0xFF, 0);
    /* d[key] = true, the presence-set idiom of filter_rules_for_dom */
    rt_index_set(d, text("div"), TRUE_VALUE);
    want("length after one write", (uint64_t)rt_len(d), 1);
    want("dict_len after one write", (uint64_t)rt_dict_len(d), 1);
    /* a different string object with equal content */
    want("contains equal key", (uint64_t)rt_contains(d, text("div")) & 0xFF, 1);
    want("contains absent key", (uint64_t)rt_contains(d, text("span")) & 0xFF, 0);
    want("reads bool back", (uint64_t)rt_index_get(d, text("div")), (uint64_t)TRUE_VALUE);
    rt_index_set(d, text("div"), TAG_INT(5));
    want("overwrite keeps length", (uint64_t)rt_len(d), 1);
    want("overwrite value", (uint64_t)rt_index_get(d, text("div")), (uint64_t)TAG_INT(5));
    /* integer keys, and enough of them to force growth */
    RV e = rt_dict_new(8);
    for (int i = 0; i < 100; i++) rt_index_set(e, TAG_INT(i), TAG_INT(i * 3));
    want("length after 100 writes", (uint64_t)rt_len(e), 100);
    want("value 99 after growth", (uint64_t)rt_index_get(e, TAG_INT(99)), (uint64_t)TAG_INT(297));
    want("contains int key", (uint64_t)rt_contains(e, TAG_INT(64)) & 0xFF, 1);
    want("keys length", (uint64_t)rt_len(rt_dict_keys(e)), 100);
    want("dicts are independent", (uint64_t)rt_len(d), 1);
    want("rt_dict_contains is defined", rt_dict_contains != 0, 1);
    if (rt_dict_contains) {
        want("dict_contains equal key", rt_dict_contains(d, text("div")) != 0, 1);
        want("dict_contains absent key", rt_dict_contains(d, text("p")) != 0, 0);
    }
    want("rt_dict_copy is defined", rt_dict_copy != 0, 1);
    if (rt_dict_copy) {
        RV c = rt_dict_copy(d);
        rt_index_set(c, text("p"), TAG_INT(1));
        want("copy has both keys", (uint64_t)rt_len(c), 2);
        want("copy leaves the source alone", (uint64_t)rt_len(d), 1);
    }
    want("rt_dict_remove is defined", rt_dict_remove != 0, 1);
    if (rt_dict_remove) {
        want("remove absent key", rt_dict_remove(d, text("p")) != 0, 0);
        want("remove present key", rt_dict_remove(d, text("div")) != 0, 1);
        want("length after remove", (uint64_t)rt_len(d), 0);
    }
}

static uint64_t bits_of(double d)
{
    uint64_t u;
    __builtin_memcpy(&u, &d, 8);
    return u;
}

/* CSS colours: channels box and unbox an f64, alpha is `parse_f64()` read
 * through the inline-optional helpers (tag & 3 != 0 means present). */
static void float_case(void)
{
    /* Check the boxed word itself, and clear xmm0 before unboxing: with an
     * integer-register signature a bare round trip still "passes", because the
     * argument is left behind in xmm0. 2 is the float tag. */
    want("box 255.0", (uint64_t)rt_value_float(255.0), bits_of(255.0) | 2);
    __asm__ volatile("xorps %%xmm0, %%xmm0" ::: "xmm0");
    want("unbox 255.0", bits_of(rt_value_as_float((RV)(bits_of(255.0) | 2))), bits_of(255.0));
    RV half = rt_string_to_float(text("0.5"));
    want("parse 0.5", bits_of(rt_value_as_float(half)), bits_of(0.5));
    want("parse of non-number", (uint64_t)rt_string_to_float(text("x")), (uint64_t)NIL_VALUE);
    want("rt_option_float_tag is defined", rt_option_float_tag != 0, 1);
    want("rt_option_float_bits is defined", rt_option_float_bits != 0, 1);
    if (rt_option_float_tag && rt_option_float_bits) {
        want("present optional", (rt_option_float_tag(half) & 3) != 0, 1);
        want("optional value", (uint64_t)rt_option_float_bits(half), bits_of(0.5));
        want("absent optional", (rt_option_float_tag(NIL_VALUE) & 3) != 0, 0);
    }
}

static void text_case(void)
{
    RV css = text("blur(var(--b)) var(--c)");
    want("find", (uint64_t)rt_string_find(css, text("var(")), 5);
    want("find at 0", (uint64_t)rt_string_find(css, text("blur")), 0);
    want("find absent", (uint64_t)rt_string_find(css, text("calc(")), (uint64_t)-1);
    want("find needle longer than text", (uint64_t)rt_string_find(text("a"), text("ab")), (uint64_t)-1);
    want("rfind", (uint64_t)rt_string_rfind(css, text("var(")), 15);
    want("rfind absent", (uint64_t)rt_string_rfind(css, text("calc(")), (uint64_t)-1);
    /* `css.index_of("var(") >= 0` guards the whole var() pass */
    want("index_of", (uint64_t)rt_index_of(css, text("var(")), 5);
    want("rt_string_parse_int is defined", rt_string_parse_int != 0, 1);
    if (rt_string_parse_int) {
        want("parse 24", (uint64_t)rt_string_parse_int(text("24")), (uint64_t)TAG_INT(24));
        want("parse padded -7", (uint64_t)rt_string_parse_int(text(" -7 ")), (uint64_t)TAG_INT(-7));
        want("parse 24px", (uint64_t)rt_string_parse_int(text("24px")), (uint64_t)NIL_VALUE);
        want("parse i64 overflow", (uint64_t)rt_string_parse_int(text("9223372036854775808")), (uint64_t)NIL_VALUE);
        want("parse empty", (uint64_t)rt_string_parse_int(text("")), (uint64_t)NIL_VALUE);
    }
}

/* A released array must be reused, or full-frame scratch buffers leak. */
static void array_free_case(void)
{
    want("rt_array_free is defined", rt_array_free != 0, 1);
    if (!rt_array_free) return;
    RV first = 0;
    for (int round = 0; round < 600; round++) { /* 600 * 992 KiB > the 512 MiB heap */
        RV a = rt_array_new(TAG_INT(0x1F000));
        if (round == 0) first = a;
        else if (a != first) { want("released array is reused", (uint64_t)a, (uint64_t)first); return; }
        rt_array_free(a);
    }
    RV grown = rt_array_new(TAG_INT(16)); /* grown storage moves out of line */
    for (int i = 0; i < 5000; i++) rt_array_push(grown, TAG_INT(i));
    RV keep = rt_array_new(TAG_INT(16));
    rt_array_push(keep, TAG_INT(7));
    rt_array_free(grown);
    rt_array_free(grown); /* second release is ignored */
    rt_array_free(NIL_VALUE);
    rt_array_free(text("not an array"));
    want("neighbour survives", (uint64_t)rt_index_get(keep, TAG_INT(0)), (uint64_t)TAG_INT(7));

    /* A stale pointer whose memory was handed out again must not free part of
     * the new owner. The new array holds a copy of a real array header exactly
     * where the stale pointer points; only the allocator can tell it apart. */
    RV low = rt_array_new(TAG_INT(16));
    RV stale = rt_array_new(TAG_INT(16));
    RV top = rt_array_new(TAG_INT(16)); /* keeps the freed pair inside the heap */
    uint64_t header[4];
    for (int i = 0; i < 4; i++) header[i] = ((uint64_t *)((uint64_t)stale & ~7UL))[i];
    rt_array_free(low);
    rt_array_free(stale);
    RV owner = rt_array_new(TAG_INT(40)); /* reuses the coalesced pair */
    want("freed pair is reused", (uint64_t)owner, (uint64_t)low);
    for (int i = 0; i < 40; i++) rt_array_push(owner, TAG_INT(i));
    for (int i = 0; i < 4; i++) ((uint64_t *)((uint64_t)stale & ~7UL))[i] = header[i];
    uint64_t before = ((uint64_t *)((uint64_t)stale & ~7UL))[0];
    rt_array_free(stale);
    want("stale release leaves the new owner alone", ((uint64_t *)((uint64_t)stale & ~7UL))[0], before);
    rt_array_free(top);

    /* Text is shared: "" and repeated literals are one object each. Releasing an
     * array must leave its text elements alone, and text itself is refused. */
    static const char word[] = "shared literal";
    RV lit = rt_string_new_literal((RV)word, 14);
    RV empty = rt_string_new(0, 0);
    want("a repeated literal is one object", (uint64_t)rt_string_new_literal((RV)word, 14), (uint64_t)lit);
    want("empty text is one object", (uint64_t)rt_string_new(0, 0), (uint64_t)empty);
    /* Walking a text by character must not make an object per step. */
    RV l = (RV)rt_slice_text_bytes(lit, 7, 8, 1), high = (RV)rt_slice_text_bytes(text("\xC3\xA9"), 1, 2, 1);
    want("one byte of text is one object", (uint64_t)rt_slice_text_bytes(text("all"), 1, 2, 1), (uint64_t)l);
    want("one byte of text has its value", (uint64_t)rt_string_find(l, text("l")), (uint64_t)rt_string_find(text("l"), text("l")));
    want("other bytes are other objects", (uint64_t)l != (uint64_t)rt_slice_text_bytes(lit, 0, 1, 1) && l != high, 1);
    want("a byte above 127 is kept", *(unsigned char *)(((uint64_t)high & ~7UL) + 16), 0xA9);
    want("an empty slice is the empty text", (uint64_t)rt_slice_text_bytes(lit, 3, 3, 1), (uint64_t)empty);
    want("a slice past the end is the empty text", (uint64_t)rt_slice_text_bytes(lit, 40, 50, 1), (uint64_t)empty);
    RV texts = rt_array_new(TAG_INT(16));
    rt_array_push(texts, lit);
    rt_array_push(texts, lit);
    rt_array_push(texts, empty);
    uint64_t was[2] = {((uint64_t *)((uint64_t)lit & ~7UL))[0], ((uint64_t *)((uint64_t)empty & ~7UL))[0]};
    rt_array_free(texts);
    rt_array_free(lit);
    rt_array_free(empty);
    RV reuse = rt_array_new(TAG_INT(16)); /* would land on a released text */
    want("literal header is untouched", ((uint64_t *)((uint64_t)lit & ~7UL))[0], was[0]);
    want("empty header is untouched", ((uint64_t *)((uint64_t)empty & ~7UL))[0], was[1]);
    want("literal text is untouched", (uint64_t)rt_string_find(lit, text("literal")), (uint64_t)rt_string_find(text(word), text("literal")));
    rt_array_free(reuse);

    /* A static object, inside or outside the kernel image, is never released. */
    static uint64_t fixed[16] __attribute__((aligned(16)));
    for (int i = 0; i < 4; i++) fixed[i] = header[i];
    rt_array_free((RV)((uint64_t)fixed | 1UL));
    want("static array is left alone", fixed[0], header[0]);
    /* Heap-tagged garbage must be refused without reading it: this faults. */
    rt_array_free((RV)0x7ffffffff001UL);
}

static RV boxed(double d) { return (RV)((bits_of(d) & ~7UL) | 2); }

/* Conversions out of a tagged value: false that reads as true and -1 that
 * reads as 2^61-1 are silent. A raw C 1 must stay true. */
static void value_case(void)
{
    want("unbox -1", (uint64_t)rt_value_unbox_int(TAG_INT(-1)), (uint64_t)-1);
    want("unbox 7", (uint64_t)rt_value_unbox_int(TAG_INT(7)), 7);
    want("as_int -5", (uint64_t)rt_value_as_int(TAG_INT(-5)), (uint64_t)-5);
    want("text of -5", (uint64_t)rt_contains(rt_value_to_string(TAG_INT(-5)), text("-5")) & 0xFF, 1);
    want("truthy false", (uint64_t)rt_value_truthy(FALSE_VALUE) & 0xFF, 0);
    want("truthy true", (uint64_t)rt_value_truthy(TRUE_VALUE) & 0xFF, 1);
    want("truthy nil", (uint64_t)rt_value_truthy(NIL_VALUE) & 0xFF, 0);
    want("truthy 0", (uint64_t)rt_value_truthy(TAG_INT(0)) & 0xFF, 0);
    want("truthy 0.0", (uint64_t)rt_value_truthy(boxed(0.0)) & 0xFF, 0);
    want("truthy 0.5", (uint64_t)rt_value_truthy(boxed(0.5)) & 0xFF, 1);
    want("truthy text", (uint64_t)rt_value_truthy(text("")) & 0xFF, 1);
    want("as_bool false", (uint64_t)rt_value_as_bool(FALSE_VALUE) & 0xFF, 0);
    want("as_bool true", (uint64_t)rt_value_as_bool(TRUE_VALUE) & 0xFF, 1);
    want("truthy raw 1", (uint64_t)rt_value_truthy(1) & 0xFF, 1);
    /* Numbers that do not fit the 61 bits of an immediate. */
    RV most = rt_value_int(INT64_MAX), big = rt_value_int(1L << 60);
    want("INT64_MAX survives", (uint64_t)rt_value_unbox_int(most), INT64_MAX);
    want("INT64_MIN survives", (uint64_t)rt_value_unbox_int(rt_value_int(INT64_MIN)), (uint64_t)INT64_MIN);
    want("2^60 survives", (uint64_t)rt_value_unbox_int(big), 1UL << 60);
    want("as_int of 2^60", (uint64_t)rt_value_as_int(big), 1UL << 60);
    want("2^60-1 stays immediate", (uint64_t)rt_value_int((1L << 60) - 1), ((1UL << 60) - 1) << 3);
    want("-2^60 stays immediate", (uint64_t)rt_value_int(-(1L << 60)), 1UL << 63);
    want("equal wide numbers", (uint64_t)rt_native_eq(big, rt_value_int(1L << 60)) & 0xFF, 1);
    want("different wide numbers", (uint64_t)rt_native_eq(big, most) & 0xFF, 0);
    want("text of 2^60", (uint64_t)rt_contains(rt_value_to_string(big), text("1152921504606846976")) & 0xFF, 1);
    want("text of a wide u64", (uint64_t)rt_contains(rt_value_to_string(rt_value_u64(-1)), text("18446744073709551615")) & 0xFF, 1);
    want("any 2^60 - 1", (uint64_t)rt_any_sub(big, TAG_INT(1)), ((1UL << 60) - 1) << 3);
    want("any 2^60 > 5", (uint64_t)rt_any_gt(big, TAG_INT(5)) & 0xFF, 1);
    want("any 2^60 + 1", (uint64_t)rt_value_unbox_int(rt_any_add(big, TAG_INT(1))), (1UL << 60) + 1);
    want("as_bool raw 1", (uint64_t)rt_value_as_bool(1) & 0xFF, 1);
}

/* Operations on `any` values against the hosted runtime's answers. A missing
 * one is linked as "return 0". */
static void any_case(void)
{
    want("any 2 + 3", (uint64_t)rt_any_add(TAG_INT(2), TAG_INT(3)), (uint64_t)TAG_INT(5));
    want("any 1.5 + 2", (uint64_t)rt_any_add(boxed(1.5), TAG_INT(2)), (uint64_t)boxed(3.5));
    want("any 0.5 + 0.25", (uint64_t)rt_any_add(boxed(0.5), boxed(0.25)), (uint64_t)boxed(0.75));
    int all = rt_any_sub && rt_any_mul && rt_any_div && rt_any_gt && rt_any_ge && rt_any_cast_int;
    want("rt_any_* are defined", all, 1);
    if (!all) return;
    want("any 3 - 5", (uint64_t)rt_any_sub(TAG_INT(3), TAG_INT(5)), (uint64_t)TAG_INT(-2));
    want("any 1 - 0.25", (uint64_t)rt_any_sub(TAG_INT(1), boxed(0.25)), (uint64_t)boxed(0.75));
    want("any -4 * 6", (uint64_t)rt_any_mul(TAG_INT(-4), TAG_INT(6)), (uint64_t)TAG_INT(-24));
    want("any 0.5 * 10", (uint64_t)rt_any_mul(boxed(0.5), TAG_INT(10)), (uint64_t)boxed(5.0));
    want("any -7 / 2", (uint64_t)rt_any_div(TAG_INT(-7), TAG_INT(2)), (uint64_t)TAG_INT(-3));
    want("any 7 / 0", (uint64_t)rt_any_div(TAG_INT(7), TAG_INT(0)), 0);
    want("any 1 / 4.0", (uint64_t)rt_any_div(TAG_INT(1), boxed(4.0)), (uint64_t)boxed(0.25));
    want("any -1 > 1", (uint64_t)rt_any_gt(TAG_INT(-1), TAG_INT(1)) & 0xFF, 0);
    want("any 1.5 > 1", (uint64_t)rt_any_gt(boxed(1.5), TAG_INT(1)) & 0xFF, 1);
    want("any 2 >= 2", (uint64_t)rt_any_ge(TAG_INT(2), TAG_INT(2)) & 0xFF, 1);
    want("any 2 > 2", (uint64_t)rt_any_gt(TAG_INT(2), TAG_INT(2)) & 0xFF, 0);
    want("cast -9", (uint64_t)rt_any_cast_int(TAG_INT(-9)), (uint64_t)-9);
    want("cast -2.75", (uint64_t)rt_any_cast_int(boxed(-2.75)), (uint64_t)-2);
    want("cast one ASCII digit is its code point", (uint64_t)rt_any_cast_int(text("7")), 55);
    want("cast one multi-byte character", (uint64_t)rt_any_cast_int(text("\xE2\x82\xAC")), 0x20AC);
    want("cast longer text parses", (uint64_t)rt_any_cast_int(text("42")), 42);
    want("to_int of text", (uint64_t)rt_to_int_dynamic(text("42")), 42);
    /* `"y".ord().to_i64()` hands over a raw 121, which carries the heap tag */
    want("to_int of a raw 121 reads no memory", (uint64_t)rt_to_int_dynamic(121), 121);
    /* `text.byte_at(i) == 60` compares raw bytes; '!' is 33 */
    want("raw 33 == raw 60 reads no memory", (uint64_t)rt_native_eq(33, 60) & 0xFF, 0);
    want("raw 33 == raw 33", (uint64_t)rt_native_eq(33, 33) & 0xFF, 1);
    want("cast true", (uint64_t)rt_any_cast_int(TRUE_VALUE), 1);
    want("cast false", (uint64_t)rt_any_cast_int(FALSE_VALUE), 0);
}

/* A packed [u8] was never cleared: its type word also carries the flag. */
static void clear_case(void)
{
    RV bytes = rt_bytes_alloc(TAG_INT(16));
    RV next = rt_array_new(TAG_INT(4));
    for (int i = 0; i < 4; i++) rt_array_push(next, TAG_INT(70 + i));
    rt_array_clear(bytes);
    want("cleared bytes", (uint64_t)rt_len(bytes), 0);
    want("neighbour survives", (uint64_t)rt_index_get(next, TAG_INT(3)), (uint64_t)TAG_INT(73));
    rt_array_clear(next);
    want("cleared slots", (uint64_t)rt_len(next), 0);
}

/* Paint code builds CSS and Draw IR from "{number}". A float used to print as
 * its raw bits. An immediate float lost its low 3 bits, so the text is the
 * shortest decimal that boxes to the same word: 0.1, not 0.09999999999999998. */
static void float_text_case(void)
{
    static const struct { double value; const char *expected; } cases[] = {
        {20.75, "20.75"}, {0.1, "0.1"}, {-0.35, "-0.35"}, {1.0, "1.0"}, {0.0, "0.0"},
        {-3.0, "-3.0"}, {1.0 / 3.0, "0.3333333333333333"}, {0.0625, "0.0625"}, {3840.5, "3840.5"},
        {1234567.891, "1234567.891"}, {0.0001, "0.0001"}, {9007199254740992.0, "9007199254740992.0"},
        {1e20, "100000000000000000000.0"}, {__builtin_inf(), "inf"}, {-__builtin_inf(), "-inf"},
    };
    for (unsigned i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        RV got = rt_value_to_string(boxed(cases[i].value));
        want(cases[i].expected, (uint64_t)rt_native_eq(got, text(cases[i].expected)) & 0xFF, 1);
    }
    /* reads back as the same number */
    for (int i = 1; i < 2000; i++) {
        RV v = boxed((double)i * 0.37 - 311.0);
        RV back = rt_string_to_float(rt_value_to_string(v));
        if ((uint64_t)boxed(rt_value_as_float(back)) != (uint64_t)v) { want("float text round trip", (uint64_t)i, 0); return; }
    }
}

/* Native code sends `x.slice(a, b)` here for text and for arrays. */
static void slice_case(void)
{
    RV a = rt_array_new(4 << 3);
    for (int i = 0; i < 4; i++) rt_array_push(a, (RV)((10 + i) << 3));
    RV s = (RV)rt_slice_text_bytes((int64_t)a, 1, 3, 1);
    want("array slice length", (uint64_t)rt_len(s) , 2);
    want("array slice first", (uint64_t)rt_index_get(s, 0), 11 << 3);
    want("array slice last", (uint64_t)rt_index_get(s, 1 << 3), 12 << 3);
    want("array slice is a copy", s != a, 1);
    want("array slice past the end", (uint64_t)rt_len((RV)rt_slice_text_bytes((int64_t)a, 2, 99, 1)), 2);
    want("array slice from the end", (uint64_t)rt_index_get((RV)rt_slice_text_bytes((int64_t)a, -1, 4, 1), 0), 13 << 3);
    want("empty array slice", (uint64_t)rt_len((RV)rt_slice_text_bytes((int64_t)a, 3, 1, 1)), 0);
    /* `items.remove(i)`; raising a window to the front goes through it */
    want("array remove returns the element", (uint64_t)rt_collection_remove(a, 1 << 3), 11 << 3);
    want("array remove length", (uint64_t)rt_len(a), 3);
    want("array remove keeps the first", (uint64_t)rt_index_get(a, 0), 10 << 3);
    want("array remove moves the next down", (uint64_t)rt_index_get(a, 1 << 3), 12 << 3);
    want("array remove keeps the last", (uint64_t)rt_index_get(a, 2 << 3), 13 << 3);
    RV d = rt_dict_new(4 << 3);
    rt_index_set(d, text("a"), 1 << 3);
    rt_index_set(d, text("b"), 2 << 3);
    want("dict remove returns the value", (uint64_t)rt_collection_remove(d, text("a")), 1 << 3);
    want("dict remove length", (uint64_t)rt_dict_len(d) & 0xFF, 1);
    want("text slice", (uint64_t)rt_native_eq((RV)rt_slice_text_bytes((int64_t)text("window"), 1, 4, 1), text("ind")) & 0xFF, 1);
}

/* `list.push(x)` on [u32]: compiled code stores into free capacity itself and
 * hands the raw x to the runtime only when the array must grow. Decoding that
 * as a tagged value divided elements 16, 128, 256, ... by eight. */
static void typed_push_case(void)
{
    RV a = rt_array_new(TAG_INT(16));
    for (uint64_t i = 0; i < 300; i++) rt_typed_words_u32_push(a, (RV)(0x8C28F000u + i));
    want("typed push length", (uint64_t)rt_len(a), 300);
    want("typed push first", (uint64_t)rt_index_get(a, TAG_INT(0)), (uint64_t)0x8C28F000u << 3);
    want("typed push at growth", (uint64_t)rt_index_get(a, TAG_INT(16)), (uint64_t)0x8C28F010u << 3);
    want("typed push last", (uint64_t)rt_index_get(a, TAG_INT(299)), (uint64_t)0x8C28F12Bu << 3);
    rt_typed_words_u32_push(a, (RV)0xFFFFFFFFu);
    want("typed push keeps 32 bits", (uint64_t)rt_index_get(a, TAG_INT(300)), (uint64_t)0xFFFFFFFFu << 3);
}

static void trap_case(void)
{
    want("type traps are defined", rt_typed_words_byte_write_trap && rt_typed_f64_store_type_trap
         && rt_value_not_callable, 1);
}

/* Write-back of a `mut` array parameter: clear(param), extend(param, result).
 * With a "return 0" stub the caller's array is left empty. */
static void extend_case(void)
{
    want("rt_array_extend_i64 is defined", rt_array_extend_i64 != 0, 1);
    if (!rt_array_extend_i64) return;
    RV a = rt_array_new(TAG_INT(2)), b = rt_array_new(TAG_INT(4));
    for (int i = 0; i < 300; i++) rt_array_push(b, TAG_INT(i - 1));
    rt_array_push(a, TAG_INT(-7));
    want("extend all", rt_array_extend_i64(a, b, -1), 1);
    want("extend all length", (uint64_t)rt_len(a), 301);
    want("extend keeps the old element", (uint64_t)rt_index_get(a, TAG_INT(0)), (uint64_t)TAG_INT(-7));
    want("extend first", (uint64_t)rt_index_get(a, TAG_INT(1)), (uint64_t)TAG_INT(-1));
    want("extend last", (uint64_t)rt_index_get(a, TAG_INT(300)), (uint64_t)TAG_INT(298));
    want("extend leaves the source alone", (uint64_t)rt_len(b), 300);
    want("extend counted", rt_array_extend_i64(a, b, 3), 1);
    want("extend counted length", (uint64_t)rt_len(a), 304);
    want("extend past the source", rt_array_extend_i64(a, b, 1000), 1);
    want("extend past the source length", (uint64_t)rt_len(a), 604);
    want("extend self", rt_array_extend_i64(b, b, -1), 1);
    want("extend self length", (uint64_t)rt_len(b), 600);
    want("extend self last", (uint64_t)rt_index_get(b, TAG_INT(599)), (uint64_t)TAG_INT(298));
    want("extend nil", rt_array_extend_i64(NIL_VALUE, b, -1), 0);
    want("extend from text", rt_array_extend_i64(a, text("x"), -1), 0);
    RV bytes = rt_bytes_alloc(TAG_INT(2));
    rt_index_set(bytes, TAG_INT(0), TAG_INT(16));
    rt_index_set(bytes, TAG_INT(1), TAG_INT(200));
    RV slots = rt_array_new(TAG_INT(2)), packed = rt_bytes_alloc(TAG_INT(1));
    want("bytes into slots", rt_array_extend_i64(slots, bytes, -1), 1);
    want("byte 200 as a slot", (uint64_t)rt_index_get(slots, TAG_INT(1)), (uint64_t)TAG_INT(200));
    for (int i = 0; i < 200; i++) rt_array_extend_i64(packed, bytes, -1);
    want("bytes into bytes length", (uint64_t)rt_len(packed), 401);
    want("bytes into bytes last", (uint64_t)rt_index_get(packed, TAG_INT(400)), (uint64_t)TAG_INT(200));
    want("slots into bytes", rt_array_extend_i64(packed, slots, 1), 1);
    want("slot 16 as a byte", (uint64_t)rt_index_get(packed, TAG_INT(401)), (uint64_t)TAG_INT(16));
}

static int serial_has(const char *s)
{
    serial_text[serial_len] = 0;
    return (int)((uint64_t)rt_contains(text(serial_text), text(s)) & 0xFF);
}

/* The number after `key` in the captured serial text, or 0. */
static uint64_t serial_number(const char *key)
{
    for (uint32_t i = 0; i < serial_len; i++) {
        uint32_t k = 0;
        while (key[k] && i + k < serial_len && serial_text[i + k] == key[k]) k++;
        if (key[k]) continue;
        uint64_t n = 0;
        for (i += k; i < serial_len && serial_text[i] >= '0' && serial_text[i] <= '9'; i++)
            n = n * 10 + (uint64_t)(serial_text[i] - '0');
        return n;
    }
    return 0;
}

/* `zone != SnapZone.None_` makes a new enum object and calls rt_native_neq.
 * The compare went by address, so it was always true. */
static void enum_equality_case(void)
{
    want("same variant is equal", (uint64_t)rt_native_eq(rt_enum_new(7, 2, NIL_VALUE), rt_enum_new(7, 2, NIL_VALUE)) & 0xFF, 1);
    want("same variant is not unequal", (uint64_t)rt_native_neq(rt_enum_new(7, 2, NIL_VALUE), rt_enum_new(7, 2, NIL_VALUE)) & 0xFF, 0);
    want("other variant", (uint64_t)rt_native_neq(rt_enum_new(7, 2, NIL_VALUE), rt_enum_new(7, 3, NIL_VALUE)) & 0xFF, 1);
    want("other enum type", (uint64_t)rt_native_neq(rt_enum_new(7, 2, NIL_VALUE), rt_enum_new(8, 2, NIL_VALUE)) & 0xFF, 1);
    want("equal text payload", (uint64_t)rt_native_eq(rt_enum_new(7, 1, text("ab")), rt_enum_new(7, 1, text("ab"))) & 0xFF, 1);
    want("other text payload", (uint64_t)rt_native_eq(rt_enum_new(7, 1, text("ab")), rt_enum_new(7, 1, text("ac"))) & 0xFF, 0);
    want("other number payload", (uint64_t)rt_native_eq(rt_enum_new(7, 1, TAG_INT(4)), rt_enum_new(7, 1, TAG_INT(5))) & 0xFF, 0);
    want("enum and text", (uint64_t)rt_native_eq(rt_enum_new(7, 1, NIL_VALUE), text("ab")) & 0xFF, 0);
    want("enum and nil", (uint64_t)rt_native_eq(rt_enum_new(7, 1, NIL_VALUE), NIL_VALUE) & 0xFF, 0);
    /* Some(E.A): an enum as payload */
    want("equal enum payload", (uint64_t)rt_native_eq(rt_enum_new(1, 0, rt_enum_new(7, 2, NIL_VALUE)), rt_enum_new(1, 0, rt_enum_new(7, 2, NIL_VALUE))) & 0xFF, 1);
    want("other enum payload", (uint64_t)rt_native_eq(rt_enum_new(1, 0, rt_enum_new(7, 2, NIL_VALUE)), rt_enum_new(1, 0, rt_enum_new(7, 3, NIL_VALUE))) & 0xFF, 0);
    RV list = rt_array_new(TAG_INT(4));
    rt_array_push(list, rt_enum_new(7, 1, NIL_VALUE));
    rt_array_push(list, rt_enum_new(7, 2, NIL_VALUE));
    want("enum in a list", (uint64_t)rt_contains(list, rt_enum_new(7, 2, NIL_VALUE)) & 0xFF, 1);
    want("enum not in a list", (uint64_t)rt_contains(list, rt_enum_new(7, 3, NIL_VALUE)) & 0xFF, 0);
    want("index of an enum", (uint64_t)rt_index_of(list, rt_enum_new(7, 2, NIL_VALUE)), 1);
    RV d = rt_dict_new(TAG_INT(4));
    rt_index_set(d, rt_enum_new(7, 1, NIL_VALUE), TAG_INT(11));
    rt_index_set(d, rt_enum_new(7, 2, NIL_VALUE), TAG_INT(22));
    rt_index_set(d, rt_enum_new(7, 1, NIL_VALUE), TAG_INT(33));
    want("enum key read", (uint64_t)rt_index_get(d, rt_enum_new(7, 1, NIL_VALUE)), 33 << 3);
    want("other enum key", (uint64_t)rt_index_get(d, rt_enum_new(7, 2, NIL_VALUE)), 22 << 3);
}

static RV numbers(int n, int last)
{
    RV a = rt_array_new(TAG_INT(4));
    for (int i = 0; i < n; i++) rt_array_push(a, TAG_INT(i == n - 1 ? last : i));
    return a;
}

/* Arrays went by address too: the glyph memo asks `cells == cells`, never hit,
 * and kept one more entry for every glyph drawn. */
static void array_equality_case(void)
{
    want("equal arrays", (uint64_t)rt_native_eq(numbers(9, 5), numbers(9, 5)) & 0xFF, 1);
    want("equal arrays are not unequal", (uint64_t)rt_native_neq(numbers(9, 5), numbers(9, 5)) & 0xFF, 0);
    want("last element differs", (uint64_t)rt_native_eq(numbers(9, 5), numbers(9, 6)) & 0xFF, 0);
    want("length differs", (uint64_t)rt_native_eq(numbers(9, 8), numbers(8, 7)) & 0xFF, 0);
    want("empty arrays", (uint64_t)rt_native_eq(numbers(0, 0), numbers(0, 0)) & 0xFF, 1);
    RV x = rt_array_new(TAG_INT(1)), y = rt_array_new(TAG_INT(1));
    rt_array_push(x, text("ab"));
    rt_array_push(y, text("ab"));
    want("equal texts inside", (uint64_t)rt_native_eq(x, y) & 0xFF, 1);
    rt_array_push(x, numbers(3, 1));
    rt_array_push(y, numbers(3, 2));
    want("nested arrays differ", (uint64_t)rt_native_eq(x, y) & 0xFF, 0);
    /* [u32] keeps bare numbers; this one ends in the heap tag. */
    x = rt_array_new(TAG_INT(1));
    y = rt_array_new(TAG_INT(1));
    rt_array_push(x, 0xFFF3F4F9L);
    rt_array_push(y, 0xFFF3F4F1L);
    want("pixels are no pointers", (uint64_t)rt_native_eq(x, y) & 0xFF, 0);
    want("nor alone", (uint64_t)rt_native_eq(0xFFF3F4F9L, 0xFFF3F4F1L) & 0xFF, 0);
    want("equal bytes", (uint64_t)rt_native_eq(rt_bytes_alloc(TAG_INT(5)), rt_bytes_alloc(TAG_INT(5))) & 0xFF, 1);
    want("other byte count", (uint64_t)rt_native_eq(rt_bytes_alloc(TAG_INT(5)), rt_bytes_alloc(TAG_INT(4))) & 0xFF, 0);
    x = rt_tuple_new(2);
    y = rt_tuple_new(2);
    rt_tuple_set(x, 0, TAG_INT(1)); rt_tuple_set(x, 1, text("k"));
    rt_tuple_set(y, 0, TAG_INT(1)); rt_tuple_set(y, 1, text("k"));
    want("equal tuples", (uint64_t)rt_native_eq(x, y) & 0xFF, 1);
    rt_tuple_set(y, 1, text("l"));
    want("other tuple", (uint64_t)rt_native_eq(x, y) & 0xFF, 0);
    /* a text against a bare literal */
    static const char lit[] __attribute__((aligned(8))) = "KeyA";
    want("text and literal", (uint64_t)rt_string_eq(text("KeyA"), (RV)(uintptr_t)lit) & 0xFF, 1);
    want("text and other literal", (uint64_t)rt_string_eq(text("KeyB"), (RV)(uintptr_t)lit) & 0xFF, 0);
    want("text or literal", (uint64_t)rt_text_eq_any(text("KeyA"), (RV)(uintptr_t)lit) & 0xFF, 1);
}

/* join built one text per element and released none: a theme switch lost
 * 76 MB. Only the result may stay. */
static void array_join_case(void)
{
    RV a = rt_array_new(TAG_INT(4));
    want("join nothing", (uint64_t)rt_len(rt_array_join(a, text(", "))), 0);
    want("join no array", (uint64_t)rt_len(rt_array_join(NIL_VALUE, text(", "))), 0);
    rt_array_push(a, text("ab"));
    want("join one", (uint64_t)rt_string_eq(rt_array_join(a, text(", ")), text("ab")) & 0xFF, 1);
    rt_array_push(a, TAG_INT(-12));
    rt_array_push(a, text(""));
    rt_array_push(a, NIL_VALUE);
    rt_array_push(a, text("z"));
    want("join mixed", (uint64_t)rt_string_eq(rt_array_join(a, text(", ")), text("ab, -12, , nil, z")) & 0xFF, 1);
    want("join empty separator", (uint64_t)rt_string_eq(rt_array_join(a, text("")), text("ab-12nilz")) & 0xFF, 1);
    want("join nil separator", (uint64_t)rt_string_eq(rt_array_join(a, NIL_VALUE), text("ab-12nilz")) & 0xFF, 1);
    if (!rt_baremetal_heap_live_bytes) return;
    a = rt_array_new(TAG_INT(4));
    for (int i = 0; i < 500; i++) rt_array_push(a, i & 1 ? text("0123456789") : TAG_INT(7));
    RV sep = text(";");
    uint64_t before = rt_baremetal_heap_live_bytes();
    RV joined = rt_array_join(a, sep);
    uint64_t kept = rt_baremetal_heap_live_bytes() - before;
    want("join length", (uint64_t)rt_len(joined), 250 * 10 + 250 + 499);
    want("join keeps only the result", kept < 4096, 1);
}

/* Compiled code dereferences the result directly. With address * 8 the NVMe
 * driver read foreign RAM and worked only while that RAM was zero. */
static void address_of_case(void)
{
    static uint64_t record[3] __attribute__((aligned(16))) = {0, 0, ~0ull};
    RV tagged = (RV)((uint64_t)(uintptr_t)record | 1);
    want("address of a record", (uint64_t)unsafe_addr_of(tagged), (uint64_t)(uintptr_t)record);
    if ((uint64_t)unsafe_addr_of(tagged) == (uint64_t)(uintptr_t)record) {
        const uint64_t *seen = (const uint64_t *)(uintptr_t)unsafe_addr_of(tagged);
        want("first field through the address", seen[0], 0);
        want("third field through the address", seen[2], ~0ull);
    }
    want("a raw address stays", (uint64_t)unsafe_addr_of((RV)0x9a52010), 0x9a52010);
}

/* The per-frame heap line must count released memory inside the heap, not only
 * the high-water mark. */
static void heap_report_case(void)
{
    int all = rt_baremetal_heap_free_bytes && rt_baremetal_heap_report;
    want("heap report is defined", all, 1);
    if (!all) return;
    RV low = rt_array_new(TAG_INT(1000));
    RV top = rt_array_new(TAG_INT(16)); /* keeps `low` inside the heap */
    uint64_t before = rt_baremetal_heap_free_bytes();
    rt_array_free(low);
    uint64_t gained = rt_baremetal_heap_free_bytes() - before;
    want("released memory counts as free", gained >= 8000 && gained < 9000, 1);
    serial_len = 0;
    rt_baremetal_heap_report(7);
    want("the report allocates nothing", rt_baremetal_heap_free_bytes() - before, gained);
    want("frame line", serial_has("[heap] frame revision=7 free="), 1);
    want("owner lines", serial_has("[heap] live owner=0x"), 1);
    /* 1000 slots given back and 2000 taken: the next line shows the loss */
    RV kept = rt_array_new(TAG_INT(2000));
    serial_len = 0;
    rt_baremetal_heap_report(8);
    want("a loss is a negative change", serial_has(" change=-1"), 1);
    /* A buffer that came and went inside the frame shows only in the peak. */
    rt_baremetal_heap_report(8); /* the checks above allocate texts */
    rt_array_free(rt_array_new(TAG_INT(500000)));
    serial_len = 0;
    rt_baremetal_heap_report(9);
    want("nothing was lost", serial_has(" change=0 "), 1);
    uint64_t live = serial_number(" live="), peak = serial_number(" peak=");
    want("the temporary buffer is in the peak", live > 0 && peak >= live + 4000000 && peak < live + 9000000, 1);
    want("live is what is not free", live + serial_number(" free="), 512UL << 20);
    rt_array_free(kept);
    rt_array_free(top);
}

static int report(const char *name)
{
    int bad = g_bad;
    put(name);
    put(bad ? "=fail\n" : "=pass\n");
    g_bad = 0;
    return bad;
}

__attribute__((used)) static void probe_main(void)
{
    struct kernel_sigaction sa = {(void *)on_trap, SA_SIGINFO | 0x04000000UL, (void *)probe_restorer, 0};
    sys6(SYS_rt_sigaction, SIGSEGV, (long)&sa, 0, 8, 0, 0);
    /* PROT_READ|WRITE, MAP_PRIVATE|ANONYMOUS|FIXED_NOREPLACE */
    if (sys6(SYS_mmap, (long)FB_ADDR, 64L << 20, 3, 0x100022, -1, 0) != (long)FB_ADDR) {
        put("probe: cannot map the framebuffer\n");
        sys6(SYS_exit_group, 3, 0, 0, 0, 0, 0);
    }
    int rc = 0;
    scanout_case(1024, 768);
    rc |= report("simpleos_x86_64_scanout_1024x768");
    scanout_case(1920, 1080);
    rc |= report("simpleos_x86_64_scanout_1920x1080");
    scanout_case(3840, 2160);
    rc |= report("simpleos_x86_64_scanout_3840x2160");
    dict_case();
    rc |= report("simpleos_x86_64_dict");
    text_case();
    rc |= report("simpleos_x86_64_text_search");
    float_case();
    rc |= report("simpleos_x86_64_float_abi");
    array_free_case();
    rc |= report("simpleos_x86_64_array_free");
    value_case();
    rc |= report("simpleos_x86_64_value_conversions");
    float_text_case();
    rc |= report("simpleos_x86_64_float_text");
    slice_case();
    rc |= report("simpleos_x86_64_slice");
    any_case();
    rc |= report("simpleos_x86_64_any_values");
    clear_case();
    extend_case();
    trap_case();
    typed_push_case();
    rc |= report("simpleos_x86_64_array_extend");
    enum_equality_case();
    array_equality_case();
    rc |= report("simpleos_x86_64_value_equality");
    array_join_case();
    rc |= report("simpleos_x86_64_array_join");
    address_of_case();
    rc |= report("simpleos_x86_64_address_of");
    heap_report_case();
    rc |= report("simpleos_x86_64_heap_report");
    sys6(SYS_exit_group, rc, 0, 0, 0, 0, 0);
}

__asm__(".globl _start\n_start:\n xor %ebp, %ebp\n and $-16, %rsp\n call probe_main\n hlt\n");
