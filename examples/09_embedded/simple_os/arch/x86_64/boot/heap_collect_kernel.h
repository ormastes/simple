/* Kernel side of simpleos_heap_collect.h: roots, moment and report. Included at
 * the end of baremetal_stubs.c, only when the build defines
 *   SIMPLEOS_HEAP_COLLECT 1  collect when idle, or when the reserve is reached
 *                         2  the same, dead blocks filled with a pattern
 *                         3  pattern mode, and a mark after every event; the next
 *                            repaint sweeps while it allocates
 * Design: doc/05_design/simpleos_repaint_memory_region.md */
#include "../../common/simpleos_heap_collect.h"

extern char __data_start[] __attribute__((weak));
extern char __bss_end[] __attribute__((weak));
extern char __heap_start[] __attribute__((weak)), __heap_end[] __attribute__((weak));
extern char _stack_top[] __attribute__((weak));
extern int simpleos_fv_structs_registered __attribute__((weak));
extern int simpleos_packed_address_seen __attribute__((weak));

/* A host process that runs this kernel puts the end of its own stack here. */
uint64_t simpleos_heap_collect_stack_top;

#define HEAP_COLLECT_GROWTH (32ULL * 1024 * 1024) /* live growth worth a collection */
#define HEAP_COLLECT_QUIET_MS 250
#define HEAP_COLLECT_QUIET_POLLS 200000 /* without a clock */
#define HEAP_COLLECT_PLANES 5       /* the most screen-sized buffers one repaint holds */
#define HEAP_COLLECT_PORTION 16384  /* the most blocks judged between two events, */
#define HEAP_COLLECT_PORTION_MS 4   /* and the longest time spent on them */
#define HEAP_COLLECT_PER_ALLOCATION (SIMPLEOS_HEAP_COLLECT >= 3 ? 1 : 2)

static uint64_t heap_collect_starts[SIMPLEOS_COLLECT_BITS_WORDS(SIMPLEOS_BAREMETAL_HEAP_BYTES)];
static uint32_t heap_collect_pages[SIMPLEOS_COLLECT_PAGES(SIMPLEOS_BAREMETAL_HEAP_BYTES)];
static void heap_collect_report_sweep(void);
static void heap_collect_field(const char *name, uint64_t value);
static SimpleosCollector heap_collector = {
    .heap = &_heap_state, .starts = heap_collect_starts, .pages = heap_collect_pages,
    .pattern = SIMPLEOS_HEAP_COLLECT >= 2, .clock = _bm_rdtsc,
};

static inline size_t heap_collect_span(const void *p)
{
    return p ? simpleos_reclaim_span((const SimpleosHeapBlock *)p - 1) : 0;
}

/* Milliseconds since first clock use, or 0 when TSC frequency is unknown so
 * callers can fall back to poll counting without halting. */
static uint64_t heap_collect_uptime_ms(void)
{
    uint64_t frequency = _bm_tsc_frequency_hz();
    if (frequency == 0) return 0;
    if (_bm_boot_tsc == 0) _bm_boot_tsc = _bm_rdtsc();
    uint64_t elapsed = _bm_rdtsc() - _bm_boot_tsc;
    return (elapsed / frequency) * 1000ULL
         + ((elapsed % frequency) * 1000ULL) / frequency;
}

/* [from, to) without the heap and the two side tables. */
static unsigned heap_collect_globals(SimpleosCollectSpan *out, const char *from, const char *to)
{
    /* The records of the allocator and the collector own nothing. */
    const char *skip[5][2] = {
        {(const char *)&_heap_state, (const char *)(&_heap_state + 1)},
        {(const char *)&heap_collector, (const char *)(&heap_collector + 1)},
        {_heap, _heap + sizeof(_heap)},
        {(const char *)heap_collect_starts, (const char *)heap_collect_starts + sizeof(heap_collect_starts)},
        {(const char *)heap_collect_pages, (const char *)heap_collect_pages + sizeof(heap_collect_pages)},
    };
    unsigned count = 0;
    while (from < to) {
        const char *end = to, *next = to;
        for (int i = 0; i < 5; i++)
            if (skip[i][0] >= from && skip[i][0] < end) { end = skip[i][0]; next = skip[i][1]; }
        if (from < end) out[count++] = (SimpleosCollectSpan){from, end};
        from = next;
    }
    return count;
}

/* The sweep's own release: malloc and free may call the sweep. */
static uint64_t heap_collect_sweep_cycles, heap_collect_longest_portion;
static uint64_t heap_collect_live_after, heap_collect_largest_request, heap_collect_event_request;
static void heap_collect_release(void *p)
{
    simpleos_reclaim_free(&_heap_state, p);
}
/* Once: after this the collector does nothing any more. */
static void heap_collect_report_damage(const char *during)
{
    static int said;
    if (!heap_collector.damaged || said) return;
    said = 1;
    _serial_puts_impl("[heap] collect off: bad header during=");
    _serial_puts_impl(during);
    heap_collect_field(" at=", (uint64_t)(uintptr_t)heap_collector.damaged);
    heap_collect_field(" previous=", (uint64_t)(uintptr_t)heap_collector.damaged->previous);
    heap_collect_field(" span_flags=", heap_collector.damaged->span_flags);
    heap_collect_field(" used=", _heap_state.used);
    _serial_puts_impl("\r\n");
}
static void heap_collect_sweep(size_t blocks)
{
    uint64_t begin = _bm_rdtsc();
    int over = simpleos_collect_sweep(&heap_collector, blocks, heap_collect_release);
    uint64_t cycles = _bm_rdtsc() - begin;
    heap_collect_sweep_cycles += cycles;
    if (cycles > heap_collect_longest_portion) heap_collect_longest_portion = cycles;
    if (over) heap_collect_report_sweep();
    heap_collect_report_damage("sweep");
}
static void heap_collect_allocated(void *p)
{
    size_t span = heap_collect_span(p);
    if (span > heap_collect_event_request) heap_collect_event_request = span;
    simpleos_collect_allocated(&heap_collector, p);
    if (heap_collector.cursor) heap_collect_sweep(HEAP_COLLECT_PER_ALLOCATION);
}
static void heap_collect_leaving(void *p) { simpleos_collect_leaving(&heap_collector, p); }
static void heap_collect_restore(void *p) { simpleos_collect_allocated(&heap_collector, p); }
static int heap_collect_finish(void)
{
    if (!heap_collector.cursor) return 0;
    _serial_puts_impl("[heap] sweep finished for a request that did not fit\r\n");
    heap_collect_sweep(SIZE_MAX);
    return 1;
}

/* How many more buffers of `bytes` fit into the free blocks, counted up to `enough`. */
static unsigned heap_collect_room_for(uint64_t bytes, unsigned enough)
{
    unsigned n = (unsigned)((_heap_state.capacity - _heap_state.used) / bytes);
    for (unsigned bin = simpleos_reclaim_bin(bytes); bin < SIMPLEOS_HEAP_BINS && n < enough; bin++)
        for (SimpleosHeapBlock *b = _heap_state.bins[bin]; b && n < enough; b = b->free_next)
            n += (unsigned)(simpleos_reclaim_span(b) / bytes);
    return n;
}

/* Every gate of the interrupt table must lead to its fault stub or one of the
 * five PS/2 / spurious stubs in crt0.s, none of which uses the heap. Any other
 * one might change blocks during a mark or a sweep. */
extern const uint8_t _fault_stubs[] __attribute__((weak));
static int heap_collect_handlers_known(void)
{
    if (simpleos_heap_collect_stack_top) return 1; /* a host process: no interrupts */
    struct __attribute__((packed)) { uint16_t limit; uint64_t base; } table = {0, 0};
    __asm__ volatile("sidt %0" : "=m"(table));
    const unsigned char *gates = (const unsigned char *)(uintptr_t)table.base;
    if (!gates || !_fault_stubs) return 0;
    static const uint8_t ps2_vectors[5] = { 0x21, 0x27, 0x2C, 0x2F, 0xFF };
    for (unsigned i = 0; i < (table.limit + 1u) / 16; i++, gates += 16) {
        uint32_t gate[4];
        __builtin_memcpy(gate, gates, sizeof(gate));
        if (!(gate[1] & 0x8000)) continue;
        uint64_t target = (uint64_t)gate[2] << 32 | (gate[1] & 0xFFFF0000u) | (gate[0] & 0xFFFFu);
        if (target == (uint64_t)(uintptr_t)_fault_stubs + 16u * i) continue;
        int ps2_ok = 0;
        if (_ps2_stubs) {
            for (unsigned k = 0; k < 5; k++)
                if (i == ps2_vectors[k] && target == (uint64_t)(uintptr_t)_ps2_stubs + 16u * k) {
                    ps2_ok = 1;
                    break;
                }
        }
        if (!ps2_ok) return 0;
    }
    return 1;
}

static const char *heap_collect_run_now(uint64_t *cycles)
{
    uint64_t saved[6], rsp, flags;
    __asm__ volatile("movq %%rbx,0(%0); movq %%rbp,8(%0); movq %%r12,16(%0);"
                     "movq %%r13,24(%0); movq %%r14,32(%0); movq %%r15,40(%0)"
                     :: "r"(saved) : "memory");
    __asm__ volatile("movq %%rsp,%0" : "=r"(rsp));
    if (simpleos_ap_entry_count != 0) return "refused-other-processors";
    if (&simpleos_fv_structs_registered && simpleos_fv_structs_registered)
        return "refused-struct-registry";
    if (&simpleos_packed_address_seen && simpleos_packed_address_seen)
        return "refused-packed-address"; /* rt_gui_draw_text ran: an address in 32 bits */
    if (!heap_collect_handlers_known()) return "refused-interrupt-handlers";
    if (!__data_start || !__bss_end || !__heap_start || !__heap_end || !_stack_top)
        return "refused-no-symbols";
    uint64_t top = 0;
    if (rsp >= (uint64_t)(uintptr_t)__heap_end && rsp < (uint64_t)(uintptr_t)_stack_top)
        top = (uint64_t)(uintptr_t)_stack_top;
    else if (rsp < simpleos_heap_collect_stack_top &&
             simpleos_heap_collect_stack_top - rsp < (64ULL << 20))
        top = simpleos_heap_collect_stack_top;
    if (top == 0) return "refused-unknown-stack";
    SimpleosCollectSpan roots[9];
    unsigned count = heap_collect_globals(roots, __data_start, __bss_end);
    roots[count++] = (SimpleosCollectSpan){__heap_start, __heap_end};
    heap_collector.stack = (SimpleosCollectSpan){(void *)(uintptr_t)rsp, (void *)(uintptr_t)top};
    roots[count++] = heap_collector.stack;
    roots[count++] = (SimpleosCollectSpan){saved, saved + 6};
    __asm__ volatile("pushfq; popq %0; cli" : "=r"(flags) :: "memory");
    uint64_t begin = _bm_rdtsc();
    SimpleosCollectStatus status = simpleos_collect_begin(&heap_collector, roots, count);
    *cycles = _bm_rdtsc() - begin;
    if (flags & 0x200) __asm__ volatile("sti" ::: "memory");
    return status == SIMPLEOS_COLLECT_OK ? "ok" :
           status == SIMPLEOS_COLLECT_DAMAGED ? "refused-damaged-heap" : "refused";
}

static void heap_collect_field(const char *name, uint64_t value)
{
    _serial_puts_impl(name);
    serial_put_dec((int64_t)value);
}

/* Where the words lie that pattern mode wonders about: the block that holds each
 * one, by the caller that asked for it, and the start of its contents. */
static void heap_collect_print_finds(void)
{
    for (uint32_t i = 0; i < heap_collector.find_count; i++) {
        SimpleosCollectFind f = heap_collector.finds[i];
        uint64_t at = (uint64_t)(uintptr_t)f.word - (uint64_t)(uintptr_t)_heap;
        _serial_puts_impl(f.unaligned ? "[heap] find unaligned" : "[heap] find dead");
        heap_collect_field(" word=", (uint64_t)(uintptr_t)f.word);
        heap_collect_field(" value=", f.value);
        heap_collect_field(" target=", (uint64_t)(uintptr_t)(f.target + 1));
        heap_collect_field(" owner=", (uint64_t)(uintptr_t)f.target->free_next);
        if (at < _heap_state.used) {
            const SimpleosHeapBlock *b = simpleos_collect_find(&heap_collector, (size_t)at);
            if (b) {
                const uint64_t *w = (const uint64_t *)(b + 1);
                heap_collect_field(" in=", (uint64_t)(uintptr_t)b->free_next);
                heap_collect_field(" span=", simpleos_reclaim_span(b));
                heap_collect_field(" at=", (uint64_t)(uintptr_t)f.word - (uint64_t)(uintptr_t)w);
                for (int k = 0; k < 6 && (k + 1) * 8 + sizeof(*b) <= simpleos_reclaim_span(b); k++)
                    heap_collect_field(k ? "," : " words=", w[k]);
            }
        }
        _serial_puts_impl("\r\n");
    }
}

/* The mark: the part of a collection that nothing may interrupt. */
static void heap_collect(const char *reason)
{
    static uint64_t longest;
    uint64_t before = _heap_state.live_bytes, cycles = 0;
    heap_enter();
    const char *status = heap_collect_run_now(&cycles);
    heap_leave();
    uint64_t hz = _bm_tsc_frequency_hz(), us = hz ? cycles / (hz / 1000000 + 1) : 0;
    if (us > longest) longest = us;
    /* Not _heap_state.live_bytes: that still includes all that is dead. */
    heap_collect_live_after = heap_collector.marked_bytes + heap_collector.held_bytes;
    if (!heap_collector.cursor) heap_collect_live_after = _heap_state.live_bytes; /* refused: wait for growth */
    heap_collect_sweep_cycles = heap_collect_longest_portion = 0;
    _serial_puts_impl("[heap] collect reason=");
    _serial_puts_impl(reason);
    _serial_puts_impl(" status=");
    _serial_puts_impl(status);
    heap_collect_field(" us=", us);
    heap_collect_field(" cycles=", cycles);
    heap_collect_field(" longest_us=", longest);
    heap_collect_field(" headers=", heap_collector.took[0]);
    heap_collect_field(" roots=", heap_collector.took[1]);
    heap_collect_field(" blocks=", heap_collector.took[2]);
    heap_collect_field(" pattern=", heap_collector.took[3]);
    heap_collect_field(" before=", before);
    heap_collect_field(" marked=", heap_collector.marked_bytes);
    heap_collect_field(" held_reached=", heap_collector.held_reached);
    if (heap_collector.pattern) {
        heap_collect_field(" stale_marks=", heap_collector.stale_marks);
        heap_collect_field(" unaligned=", heap_collector.unaligned);
        heap_collect_field(" unaligned_start=", heap_collector.unaligned_start);
        heap_collect_field(" held_stack=", heap_collector.held_from_stack);
    }
    if (heap_collector.page_bitmap) heap_collect_field(" pages=", heap_collector.pages_read);
    heap_collect_field(" pin_visits=", heap_collector.pin_visits);
    heap_collect_field(" held_owner=", (uint64_t)(uintptr_t)heap_collector.held_example_owner);
    _serial_puts_impl("\r\n");
    heap_collect_report_damage("mark");
    if (heap_collector.pattern && !heap_collector.damaged) heap_collect_print_finds();
}

static void heap_collect_report_sweep(void)
{
    _serial_puts_impl("[heap] sweep");
    heap_collect_field(" after=", _heap_state.live_bytes);
    heap_collect_field(" kept=", heap_collector.kept_bytes);
    heap_collect_field(" kept_blocks=", heap_collector.kept_blocks);
    heap_collect_field(" freed_blocks=", heap_collector.freed_blocks);
    heap_collect_field(" held_written=", heap_collector.held_written);
    heap_collect_field(" cycles=", heap_collect_sweep_cycles);
    heap_collect_field(" longest_portion_cycles=", heap_collect_longest_portion);
    _serial_puts_impl("\r\n");
}

/* Pages [first, end) of the page allocator, one bit each in `bitmap`, page 0 first. */
void simpleos_heap_collect_pages(int64_t bitmap, int64_t first, int64_t end)
{
    heap_collector.page_first = (uint64_t)first;
    heap_collector.page_end = (uint64_t)end;
    heap_collector.page_bitmap = (const void *)(uintptr_t)bitmap;
}

/* From here on new blocks may be freed; everything live now stays for good. */
void simpleos_heap_collect_arm(void)
{
    int ok = simpleos_collect_arm(&heap_collector) == SIMPLEOS_COLLECT_OK;
    heap_collect_live_after = _heap_state.live_bytes;
    _serial_puts_impl(ok ? "[heap] collect armed" : "[heap] collect refused: damaged heap");
    heap_collect_field(" mode=", SIMPLEOS_HEAP_COLLECT);
    heap_collect_field(" live=", _heap_state.live_bytes);
    _serial_puts_impl("\r\n");
}

/* Called by the desktop loop between two events. `waiting`: input has arrived. */
void simpleos_heap_collect_tick(int64_t waiting)
{
    static uint64_t quiet_since, polls;
    static int event_seen;
    if (!heap_collector.armed) return;
    uint64_t request = heap_collect_event_request;
    if (waiting) {
        event_seen = 1;
        polls = 0;
        quiet_since = heap_collect_uptime_ms();
    }
    if (request > heap_collect_largest_request) heap_collect_largest_request = request;
    if (SIMPLEOS_HEAP_COLLECT >= 3) {
        if (waiting || !event_seen) return;
        event_seen = 0;
        if (heap_collector.cursor) { heap_enter(); heap_collect_sweep(SIZE_MAX); heap_leave(); }
        heap_collect("event");
        return;
    }
    if (heap_collector.cursor) {
        heap_enter();
        heap_collector.portion_ticks = _bm_tsc_frequency_hz() / 1000 * HEAP_COLLECT_PORTION_MS;
        heap_collect_sweep(HEAP_COLLECT_PORTION);
        heap_collector.portion_ticks = 0;
        heap_leave();
        return;
    }
    heap_collect_event_request = 0;
    uint64_t live = _heap_state.live_bytes;
    uint64_t room = sizeof(_heap) - live;
    uint64_t growth = live > heap_collect_live_after ? live - heap_collect_live_after : 0;
    int grown = growth >= HEAP_COLLECT_GROWTH;
    /* Too little left for the next large repaint: do not wait for a pause. */
    if (grown && room < sizeof(_heap) / 4 + HEAP_COLLECT_GROWTH) {
        heap_collect("reserve");
        return;
    }
    /* Enough may be free and still be in pieces too small for a screen. */
    int pieces = growth >= HEAP_COLLECT_GROWTH / 4 && heap_collect_largest_request >= sizeof(_heap) / 64 &&
                 heap_collect_room_for(heap_collect_largest_request, HEAP_COLLECT_PLANES) < HEAP_COLLECT_PLANES;
    /* Right after a repaint that took such buffers, which a drag does not. */
    if (pieces && request >= heap_collect_largest_request / 2) {
        heap_collect("pieces");
        return;
    }
    if (waiting || !(grown || pieces)) return;
    uint64_t now = heap_collect_uptime_ms();
    if (now ? now - quiet_since >= HEAP_COLLECT_QUIET_MS : ++polls >= HEAP_COLLECT_QUIET_POLLS)
        heap_collect("idle");
}
